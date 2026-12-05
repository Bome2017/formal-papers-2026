module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ding, Zhiyuan Guo, Hongju Li, Yuying
   Man, "Cryptanalysis of a Class of Ideal Secret Sharing Schemes Based on the CRT for
   Polynomial Rings", arXiv:2610.06312 (v1), https://arxiv.org/abs/2610.06312. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.ChineseRemainder
public import Mathlib.Algebra.Field.ZMod

/-!
# Chinese Remainder Theorem for Polynomial Rings (Lemma 1)

This module instantiates `PaperLib.Algebra.Polynomial.ChineseRemainder` for Lemma 1
(`\label{le: CRT}`) in Section II (`\label{Sec: prelim}`) of Jian Ding, Zhiyuan Guo, Hongju Li,
and Yuying Man, *"Cryptanalysis of a Class of Ideal Secret Sharing Schemes Based on the CRT for
Polynomial Rings"* (`arXiv:2610.06312v1`).

## Main declarations

- `Papers.«arxiv-2610.06312».crtModulusProd`, `Papers.«arxiv-2610.06312».crtCofactor`,
  `Papers.«arxiv-2610.06312».crtInvCoeff`, `Papers.«arxiv-2610.06312».crtSumWith`,
  `Papers.«arxiv-2610.06312».crtInterpolateWith`, `Papers.«arxiv-2610.06312».crtInterpolate`:
  paper-notational abbreviations into `Ring.crtCofactor`, `Ring.crtSum`, and
  `Polynomial.{crtInvCoeff, crtInterpolateWith, crtInterpolate}`.
- `Papers.«arxiv-2610.06312».crtModulusProd_ne_zero`,
  `Papers.«arxiv-2610.06312».natDegree_crtModulusProd`,
  `Papers.«arxiv-2610.06312».degree_crtModulusProd`, `Papers.«arxiv-2610.06312».X_pow_ne_zero`:
  degree and non-vanishing properties of the product modulus and $x^{d_0}$.
- `Papers.«arxiv-2610.06312».fp_polynomial_crt`,
  `Papers.«arxiv-2610.06312».fp_polynomial_crt_existsUnique`:
  Lemma 1 (`\label{le: CRT}`) specialized to $\mathbb{F}_p[x] = (\mathrm{ZMod}\, p)[X]$ with the
  explicit division form $M_i(x) = M(x) / m_i(x)$.

## Source correspondence

- `css_cryptanalysis1005-2.tex` (`arXiv:2610.06312v1`):
  - Section II, lines 102–107 (`\label{le: CRT}`, Lemma 1):
    `crtModulusProd`, `crtCofactor`, `crtInvCoeff`, `crtSumWith`, `crtInterpolateWith`,
    `crtInterpolate`, `fp_polynomial_crt`, `fp_polynomial_crt_existsUnique`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_06312

open Finset Polynomial PaperLib

section General

variable {K ι : Type*} [Field K]

/-- For any $d_0 : \mathbb{N}$, the secret modulus $m_0(x) = x^{d_0} \in K[x]$ is nonzero. -/
theorem X_pow_ne_zero (d₀ : ℕ) : (X : K[X]) ^ d₀ ≠ 0 :=
  pow_ne_zero d₀ X_ne_zero

/-- The product modulus $M(x) = \prod_{i \in s} m_i(x)$ (Lemma 1, `\label{le: CRT}`). -/
noncomputable abbrev crtModulusProd (s : Finset ι) (m : ι → K[X]) : K[X] :=
  ∏ i ∈ s, m i

/-- The CRT cofactor product $\prod_{j \in s \setminus \{i\}} m_j(x)$ matching $M(x) / m_i(x)$
when $m_i(x) \ne 0$. -/
noncomputable abbrev crtCofactor [DecidableEq ι]
    (s : Finset ι) (m : ι → K[X]) (i : ι) : K[X] :=
  Ring.crtCofactor s m i

/-- Canonical Bézout inverse polynomial $\lambda_i(x) \in K[x]$. -/
noncomputable abbrev crtInvCoeff [DecidableEq ι]
    (s : Finset ι) (m : ι → K[X]) (i : ι) : K[X] :=
  Polynomial.crtInvCoeff s m i

/-- The unreduced CRT sum $\sum_{i \in s} \lambda_i(x) M_i(x) f_i(x)$. -/
noncomputable abbrev crtSumWith [DecidableEq ι] (s : Finset ι) (m lam f : ι → K[X]) : K[X] :=
  Ring.crtSum s m f lam

/-- The reduced CRT interpolant with explicit multipliers $\lambda_i(x)$. -/
noncomputable abbrev crtInterpolateWith [DecidableEq ι]
    (s : Finset ι) (m lam f : ι → K[X]) : K[X] :=
  Polynomial.crtInterpolateWith s m lam f

/-- The canonical reduced CRT interpolant. -/
noncomputable abbrev crtInterpolate [DecidableEq ι]
    (s : Finset ι) (m f : ι → K[X]) : K[X] :=
  Polynomial.crtInterpolate s m f

/-- If every modulus $m_i(x)$ ($i \in s$) is nonzero, then $M(x) = \prod_{i \in s} m_i(x)$ is
nonzero. -/
theorem crtModulusProd_ne_zero {s : Finset ι} {m : ι → K[X]}
    (hm : ∀ i ∈ s, m i ≠ 0) : crtModulusProd s m ≠ 0 :=
  prod_ne_zero_iff.mpr hm

/-- If every modulus $m_i(x)$ ($i \in s$) is nonzero, then
$\mathrm{natDegree}(M(x)) = \sum_{i \in s} \mathrm{natDegree}(m_i(x))$. -/
theorem natDegree_crtModulusProd {s : Finset ι} {m : ι → K[X]}
    (hm : ∀ i ∈ s, m i ≠ 0) :
    (crtModulusProd s m).natDegree = ∑ i ∈ s, (m i).natDegree :=
  natDegree_prod s m hm

/-- If every modulus $m_i(x)$ ($i \in s$) is nonzero, then
$\deg(M(x)) = \sum_{i \in s} \mathrm{natDegree}(m_i(x))$ in $\mathrm{WithBot}\, \mathbb{N}$. -/
theorem degree_crtModulusProd {s : Finset ι} {m : ι → K[X]}
    (hm : ∀ i ∈ s, m i ≠ 0) :
    (crtModulusProd s m).degree = ((∑ i ∈ s, (m i).natDegree : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (crtModulusProd_ne_zero hm), natDegree_crtModulusProd hm]

end General

/-- **Lemma 1 (`\label{le: CRT}`, CRT for $\mathbb{F}_p[x]$ over a prime field $\mathbb{F}_p$).**
Let $p$ be a prime and $m_1(x), \ldots, m_k(x) \in \mathbb{F}_p[x]$ be pairwise coprime nonzero
polynomials, $M(x) = \prod_{i=1}^k m_i(x)$, $M_i(x) = M(x) / m_i(x)$, and
$\lambda_i(x) M_i(x) \equiv 1 \pmod{m_i(x)}$. Then for any $f_1(x), \ldots, f_k(x) \in
\mathbb{F}_p[x]$:
1. $f(x) \equiv f_i(x) \pmod{m_i(x)}$ for all $i \in [k]$ if and only if
   $f(x) \equiv \sum_{i=1}^k \lambda_i(x) M_i(x) f_i(x) \pmod{M(x)}$;
2. If $\deg(f(x)) < \deg(M(x))$ and $f(x) \equiv f_i(x) \pmod{m_i(x)}$ for all $i \in [k]$,
   then $f(x) = \left(\sum_{i=1}^k \lambda_i(x) M_i(x) f_i(x)\right) \bmod M(x)$ is the unique
   solution of degree strictly less than $\deg(M(x))$. -/
theorem fp_polynomial_crt {p k : ℕ} [Fact p.Prime]
    (m lam f : Fin k → (ZMod p)[X])
    (hcop : Pairwise (fun i j ↦ IsCoprime (m i) (m j)))
    (hm : ∀ i : Fin k, m i ≠ 0)
    (hlam : ∀ i : Fin k, m i ∣ lam i * ((∏ j : Fin k, m j) / m i) - 1) :
    let M : (ZMod p)[X] := ∏ j : Fin k, m j
    let crtVal : (ZMod p)[X] := ∑ i : Fin k, lam i * (M / m i) * f i
    (∀ g : (ZMod p)[X],
      (∀ i : Fin k, g % m i = f i % m i) ↔ g % M = crtVal % M) ∧
    (∀ g : (ZMod p)[X],
      g.degree < M.degree →
      (∀ i : Fin k, g % m i = f i % m i) →
      g = crtVal % M) := by
  intro M crtVal
  have hcop_set :
      Set.Pairwise ((univ : Finset (Fin k)) : Set (Fin k)) (fun i j ↦ IsCoprime (m i) (m j)) :=
    fun i _ j _ hij ↦ hcop hij
  have hlam' : ∀ i ∈ (univ : Finset (Fin k)), m i ∣ lam i * Ring.crtCofactor univ m i - 1 := by
    intro i _
    simpa [Polynomial.prod_div_eq_crtCofactor (mem_univ i) (hm i)] using hlam i
  have hsum : crtVal = Ring.crtSum univ m f lam :=
    Polynomial.sum_mul_div_mul_eq_crtSum fun i _ ↦ hm i
  refine ⟨fun g ↦ ?_, fun g hdeg hcong ↦ ?_⟩
  · simpa [hsum] using Polynomial.forall_mod_eq_iff_mod_prod_eq hcop_set hlam' g
  · simpa [hsum, Polynomial.crtInterpolateWith_def] using
      Polynomial.eq_crtInterpolateWith_of_degree_lt hcop_set hlam' hdeg (fun i _ ↦ hcong i)

/-- Existence and uniqueness form of Lemma 1 (`\label{le: CRT}`) over $\mathbb{F}_p[x]$. -/
theorem fp_polynomial_crt_existsUnique {p k : ℕ} [Fact p.Prime]
    (m f : Fin k → (ZMod p)[X])
    (hcop : Pairwise (fun i j ↦ IsCoprime (m i) (m j)))
    (hm : ∀ i : Fin k, m i ≠ 0) :
    ∃! g : (ZMod p)[X],
      g.degree < (∏ j : Fin k, m j).degree ∧ ∀ i : Fin k, g % m i = f i % m i := by
  have h := Polynomial.existsUnique_degree_lt_and_forall_mod_eq (s := (univ : Finset (Fin k)))
    f (fun i _ j _ hij ↦ hcop hij) (fun i _ ↦ hm i)
  simpa using h

end Papers.arxiv_2610_06312
