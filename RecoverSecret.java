import java.io.*;
import java.math.BigInteger;
import java.util.*;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * Recover secret using Shamir-style reconstruction.
 * Reads input JSON file path from command-line argument.
 */
public class RecoverSecret {

    // ---------- BigRational (num/den reduced, den > 0) ----------
    static final class BigRational implements Comparable<BigRational> {
        final BigInteger num;
        final BigInteger den;

        BigRational(BigInteger n, BigInteger d) {
            if (d.signum() == 0) throw new ArithmeticException("Zero denominator");
            if (d.signum() < 0) {
                n = n.negate();
                d = d.negate();
            }
            BigInteger g = n.gcd(d);
            if (!g.equals(BigInteger.ONE)) {
                n = n.divide(g);
                d = d.divide(g);
            }
            this.num = n;
            this.den = d;
        }

        static BigRational of(long n) {
            return new BigRational(BigInteger.valueOf(n), BigInteger.ONE);
        }
        static BigRational of(BigInteger n) {
            return new BigRational(n, BigInteger.ONE);
        }

        BigRational add(BigRational o) {
            return new BigRational(
                    this.num.multiply(o.den).add(o.num.multiply(this.den)),
                    this.den.multiply(o.den)
            );
        }

        BigRational subtract(BigRational o) {
            return new BigRational(
                    this.num.multiply(o.den).subtract(o.num.multiply(this.den)),
                    this.den.multiply(o.den)
            );
        }

        BigRational multiply(BigRational o) {
            return new BigRational(this.num.multiply(o.num), this.den.multiply(o.den));
        }

        BigRational divide(BigRational o) {
            if (o.num.signum() == 0) throw new ArithmeticException("Divide by zero");
            return new BigRational(this.num.multiply(o.den), this.den.multiply(o.num));
        }

        boolean isInteger() {
            return den.equals(BigInteger.ONE);
        }

        BigInteger toBigIntegerExact() {
            if (!isInteger()) throw new ArithmeticException("Not an integer: " + this);
            return num;
        }

        @Override public String toString() {
            if (den.equals(BigInteger.ONE)) return num.toString();
            return num.toString() + "/" + den.toString();
        }

        @Override
        public int compareTo(BigRational o) {
            return this.num.multiply(o.den).compareTo(o.num.multiply(this.den));
        }

        @Override
        public boolean equals(Object obj) {
            if (!(obj instanceof BigRational)) return false;
            BigRational o = (BigRational) obj;
            return this.num.equals(o.num) && this.den.equals(o.den);
        }

        @Override
        public int hashCode() {
            return Objects.hash(num, den);
        }
    }

    // ---------- Point (x, y) ----------
    static final class Pt {
        final int x;
        final BigInteger y;
        Pt(int x, BigInteger y) { this.x = x; this.y = y; }
        @Override public String toString() { return "(" + x + "," + y + ")"; }
    }

    // ---------- Result container ----------
    static final class Result {
        final Poly poly;
        final List<Pt> subset;
        final int agree;
        final BigRational f0;

        Result(Poly poly, List<Pt> subset, int agree, BigRational f0) {
            this.poly = poly; this.subset = subset; this.agree = agree; this.f0 = f0;
        }

        boolean isBetterThan(Result o) {
            if (this.agree != o.agree) return this.agree > o.agree;
            boolean aInt = this.f0 != null && this.f0.isInteger();
            boolean bInt = o.f0 != null && o.f0.isInteger();
            if (aInt != bInt) return aInt;
            if (this.f0 != null && o.f0 != null) {
                BigInteger aAbs = this.f0.num.abs().divide(this.f0.den);
                BigInteger bAbs = o.f0.num.abs().divide(o.f0.den);
                int cmp = aAbs.compareTo(bAbs);
                if (cmp != 0) return cmp < 0;
            }
            return this.subset.size() < o.subset.size();
        }
    }

    // ---------- Polynomial ----------
    static final class Poly {
        final BigRational[] a; // coefficients
        Poly(BigRational[] a) { this.a = a; }
        BigRational eval(int x) { return eval(BigInteger.valueOf(x)); }
        BigRational eval(BigInteger x) {
            BigRational s = BigRational.of(0);
            BigRational px = BigRational.of(1);
            BigRational bx = new BigRational(x, BigInteger.ONE);
            for (BigRational c : a) {
                s = s.add(c.multiply(px));
                px = px.multiply(bx);
            }
            return s;
        }
        @Override public String toString() {
            StringBuilder sb = new StringBuilder();
            for (int i = 0; i < a.length; i++) {
                if (i > 0) sb.append(" + ");
                sb.append("(").append(a[i]).append(")");
                if (i >= 1) sb.append("*x");
                if (i >= 2) sb.append("^").append(i);
            }
            return sb.toString();
        }
    }

    // ---------- Main ----------
    public static void main(String[] args) throws Exception {
        if (args.length == 0) {
            System.err.println("Usage: java RecoverSecret <jsonFile>");
            return;
        }

        String jsonFile = args[0];
        String json = readAll(new FileInputStream(jsonFile));

        int n = extractInt(json, "\"n\"\\s*:\\s*(\\d+)");
        int k = extractInt(json, "\"k\"\\s*:\\s*(\\d+)");

        List<Pt> all = extractPoints(json);
        if (all.size() != n) {
            System.err.println("Warning: Found " + all.size() + " shares but n=" + n);
        }
        all.sort(Comparator.comparingInt(p -> p.x));

        Result best = null;
        for (int[] comb : combinations(all.size(), k)) {
            List<Pt> subset = new ArrayList<>(k);
            for (int idx : comb) subset.add(all.get(idx));

            Poly poly = lagrangeInterpolatingPolynomial(subset);
            int agree = 0;
            for (Pt p : all) {
                BigRational val = poly.eval(p.x);
                if (val.equals(new BigRational(p.y, BigInteger.ONE))) agree++;
            }

            BigRational f0 = poly.eval(0);
            Result candidate = new Result(poly, subset, agree, f0);
            if (best == null || candidate.isBetterThan(best)) {
                best = candidate;
            }
        }

        if (best == null) {
            System.out.println("No solution found.");
            return;
        }

        BigRational secretR = best.poly.eval(0);
        System.out.println("k = " + k + ", n = " + n);
        System.out.println("Chosen k points: " + best.subset);
        System.out.println("Agreement with total points: " + best.agree + " / " + all.size());
        System.out.println("Recovered f(0): " + secretR);

        if (secretR.isInteger()) {
            System.out.println("Secret (integer): " + secretR.toBigIntegerExact());
        } else {
            System.out.println("Note: f(0) is rational, not an integer.");
        }
    }

    // ---------- Lagrange interpolation ----------
    static Poly lagrangeInterpolatingPolynomial(List<Pt> pts) {
        int m = pts.size() - 1;
        BigRational[] coeff = new BigRational[m + 1];
        Arrays.fill(coeff, BigRational.of(0));

        for (int i = 0; i < pts.size(); i++) {
            int xi = pts.get(i).x;
            BigInteger yi = pts.get(i).y;
            List<BigRational> basis = new ArrayList<>();
            basis.add(BigRational.of(1));
            BigRational denom = BigRational.of(1);

            for (int j = 0; j < pts.size(); j++) {
                if (j == i) continue;
                int xj = pts.get(j).x;
                basis = polyMultiplyByMonomialMinusConst(basis, BigInteger.valueOf(xj));
                denom = denom.multiply(new BigRational(BigInteger.valueOf(xi - xj), BigInteger.ONE));
            }

            BigRational scale = new BigRational(yi, BigInteger.ONE).divide(denom);
            for (int d = 0; d < basis.size(); d++) {
                BigRational prev = coeff[d];
                coeff[d] = prev.add(basis.get(d).multiply(scale));
            }
        }
        return new Poly(coeff);
    }

    static List<BigRational> polyMultiplyByMonomialMinusConst(List<BigRational> p, BigInteger c) {
        List<BigRational> res = new ArrayList<>(Collections.nCopies(p.size() + 1, BigRational.of(0)));
        for (int i = 0; i < p.size(); i++) {
            res.set(i + 1, res.get(i + 1).add(p.get(i)));
            res.set(i, res.get(i).add(p.get(i).multiply(new BigRational(c.negate(), BigInteger.ONE))));
        }
        return res;
    }

    // ---------- Utils ----------
    static List<int[]> combinations(int n, int k) {
        List<int[]> out = new ArrayList<>();
        int[] idx = new int[k];
        for (int i = 0; i < k; i++) idx[i] = i;
        while (true) {
            out.add(idx.clone());
            int i = k - 1;
            while (i >= 0 && idx[i] == i + n - k) i--;
            if (i < 0) break;
            idx[i]++;
            for (int j = i + 1; j < k; j++) idx[j] = idx[j - 1] + 1;
        }
        return out;
    }

    static int extractInt(String src, String regex) {
        Matcher m = Pattern.compile(regex).matcher(src);
        if (!m.find()) throw new IllegalArgumentException("Key not found: " + regex);
        return Integer.parseInt(m.group(1));
    }

    static List<Pt> extractPoints(String json) {
        List<Pt> pts = new ArrayList<>();
        Pattern p = Pattern.compile("\"(\\d+)\"\\s*:\\s*\\{\\s*\"base\"\\s*:\\s*\"([^\"]+)\"\\s*,\\s*\"value\"\\s*:\\s*\"([^\"]+)\"\\s*\\}");
        Matcher m = p.matcher(json);
        while (m.find()) {
            int x = Integer.parseInt(m.group(1));
            int base = Integer.parseInt(m.group(2));
            String val = m.group(3).trim();
            BigInteger y = new BigInteger(val, base);
            pts.add(new Pt(x, y));
        }
        return pts;
    }

    static String readAll(InputStream in) throws IOException {
        StringBuilder sb = new StringBuilder();
        try (BufferedReader br = new BufferedReader(new InputStreamReader(in))) {
            String line;
            while ((line = br.readLine()) != null) sb.append(line).append('\n');
        }
        return sb.toString();
    }
}
