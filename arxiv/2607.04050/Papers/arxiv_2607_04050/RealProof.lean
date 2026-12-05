module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Matthias Beck,
   "Bergeron's conjecture & a tale of two binomial coefficients", arXiv:2607.04050,
   https://arxiv.org/abs/2607.04050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import PaperLib.Combinatorics.Young.BoxGeneratingSeries
public import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.Basic
public import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.TwoRow
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Bergeron's Conjecture, Vessenes' Conjecture, and the Real-Top Binomial Proof

Formalization of Sections 1 and 2 of Tewodros Amdeberhan and Matthias Beck,
"Bergeron's conjecture & a tale of two binomial coefficients" (arXiv:2607.04050).

## Main declarations

- Section 1 (Gaussian polynomials, plethysm, and box partitions):
  - `Papers.arxiv_2607_04050.PolyCoeffLe`, `polyCoeffLe_def`, `polyCoeffLe_iff`.
  - `Papers.arxiv_2607_04050.BergeronConjecture`, `bergeronConjecture_def`,
    `bergeronConjecture_iff_int`.
  - `Papers.arxiv_2607_04050.IsSchurPositiveDiff`, `Papers.arxiv_2607_04050.VessenesConjecture`,
    `vessenesConjecture_iff_schurBasis_nonneg`, `vessenesConjecture_iff_isSchurPositiveDiff`.
  - `Papers.arxiv_2607_04050.eval_hsymmPlethysm_fin_two_one_left`,
    `Papers.arxiv_2607_04050.aeval_hsymmPlethysm_fin_two_one_X`,
    `Papers.arxiv_2607_04050.aeval_schurPoly_fin_two_one_X_eq_sum_Icc`,
    `Papers.arxiv_2607_04050.aeval_schurPoly_fin_two_one_X_coeff_nonneg`,
    `Papers.arxiv_2607_04050.bergeronConjecture_of_vessenesConjecture`,
    `Papers.arxiv_2607_04050.choose_add_le_of_polyCoeffLe`.
- Section 2 (real-top binomial coefficients and first proof):
  - `Papers.arxiv_2607_04050.ringChoose_eq_descPochhammer_div`,
    `Papers.arxiv_2607_04050.gammaChoose_eq_ringChoose_of_lt`,
    `Papers.arxiv_2607_04050.prodRatio`, `binomRatio`, `auxQuad` (with `_def`, `_one`,
    positivity, derivative, and monotonicity theorems).
  - `Papers.arxiv_2607_04050.real_choose_add_mul_ge`, `real_choose_add_mul_gt`,
    `gammaChoose_add_mul_ge`, `int_real_choose_add_mul_ge`.
  - `Papers.arxiv_2607_04050.real_choose_add_eq_sum` (Chu--Vandermonde identity).
  - `Papers.arxiv_2607_04050.choose_add_gt_of_mul_eq`, `choose_add_ge_of_mul_eq`,
    `int_choose_add_ge_of_mul_eq`, `card_boxDiagram`, `card_boxDiagram_ge_of_mul_eq`.

## Source correspondence

- `bergeron.tex` (Section 1, lines 136--199):
  - `bconjecture`: `BergeronConjecture`, `bergeronConjecture_iff_int`.
  - `\label{Vessenes}`: `VessenesConjecture`, `IsSchurPositiveDiff`,
    `vessenesConjecture_iff_schurBasis_nonneg`, `vessenesConjecture_iff_isSchurPositiveDiff`.
  - Plethysm specialization at `(1, q)` and implication to Bergeron's conjecture (lines 171--174):
    `eval_hsymmPlethysm_fin_two_one_left`, `aeval_hsymmPlethysm_fin_two_one_X`,
    `aeval_schurPoly_fin_two_one_X_eq_sum_Icc`, `bergeronConjecture_of_vessenesConjecture`.
  - `\label{thm:q=1_case}` and box-partition heuristic (lines 178--197):
    `choose_add_ge_of_mul_eq`, `choose_add_gt_of_mul_eq`, `int_choose_add_ge_of_mul_eq`,
    `card_boxDiagram`, `card_boxDiagram_ge_of_mul_eq`.
- `bergeron.tex` (Section 2, lines 203--268):
  - Real-top and Gamma binomial definitions (lines 205--212):
    `ringChoose_eq_descPochhammer_div`, `gammaChoose_eq_ringChoose_of_lt`.
  - `\label{real_case}` and proof functions (lines 220--264):
    `prodRatio`, `binomRatio`, `auxQuad`, `deriv_log_prodRatio`, `deriv_log_prodRatio_ge`,
    `strictMonoOn_prodRatio`, `strictMonoOn_binomRatio`, `real_choose_add_mul_ge`,
    `real_choose_add_mul_gt`, `gammaChoose_add_mul_ge`, `int_real_choose_add_mul_ge`.
  - Chu--Vandermonde remark (lines 266--268): `real_choose_add_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MvPolynomial PaperLib.RepresentationTheory.SymmetricGroup YoungDiagram
open scoped BigOperators Polynomial

namespace Papers.arxiv_2607_04050

/-! ### Section 1: Gaussian Polynomials, Vessenes' Conjecture, and Box Partitions -/

section Section1

/-- Coefficient-wise inequality `p ≤ q` on integer polynomials `ℤ[X]`. -/
def PolyCoeffLe (p q : ℤ[X]) : Prop :=
  ∀ k : ℕ, p.coeff k ≤ q.coeff k

/-- Defining equation for `PolyCoeffLe`. -/
theorem polyCoeffLe_def (p q : ℤ[X]) :
    PolyCoeffLe p q ↔ ∀ k : ℕ, p.coeff k ≤ q.coeff k :=
  Iff.rfl

/-- Coefficient characterization of `PolyCoeffLe`. -/
@[simp, grind =]
theorem polyCoeffLe_iff (p q : ℤ[X]) :
    PolyCoeffLe p q ↔ ∀ k : ℕ, p.coeff k ≤ q.coeff k :=
  Iff.rfl

/-- Reflexivity of coefficient-wise polynomial inequality. -/
theorem polyCoeffLe_refl (p : ℤ[X]) : PolyCoeffLe p p := fun _ ↦ le_rfl

/-- Transitivity of coefficient-wise polynomial inequality. -/
theorem polyCoeffLe_trans {p q r : ℤ[X]} (hpq : PolyCoeffLe p q) (hqr : PolyCoeffLe q r) :
    PolyCoeffLe p r :=
  fun k ↦ (hpq k).trans (hqr k)

/-- Adding coefficient-wise nonnegative polynomials preserves nonnegativity of coefficients. -/
theorem polyCoeffLe_zero_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (hf : ∀ i ∈ s, PolyCoeffLe 0 (f i)) : PolyCoeffLe 0 (∑ i ∈ s, f i) := by
  intro k
  rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum]
  exact Finset.sum_nonneg fun i hi ↦ by
    simpa only [Polynomial.lcoeff_apply, Polynomial.coeff_zero] using hf i hi k

/-- **Bergeron's conjecture**: for integers `1 ≤ a < b < c < d` with `a * d = b * c`, the
Gaussian polynomial `binom(a + d, a)_q` is coefficient-wise bounded above by `binom(b + c, b)_q`. -/
def BergeronConjecture : Prop :=
  ∀ a b c d : ℕ, 1 ≤ a → a < b → b < c → c < d → a * d = b * c →
    PolyCoeffLe (QAnalogue.polyQBinom ℤ (a + d) a) (QAnalogue.polyQBinom ℤ (b + c) b)

/-- Defining equation for `BergeronConjecture`. -/
theorem bergeronConjecture_def :
    BergeronConjecture ↔
      ∀ a b c d : ℕ, 1 ≤ a → a < b → b < c → c < d → a * d = b * c →
        PolyCoeffLe (QAnalogue.polyQBinom ℤ (a + d) a) (QAnalogue.polyQBinom ℤ (b + c) b) :=
  Iff.rfl

/-- Equivalent integer-quantified formulation of `BergeronConjecture` avoiding `Int.toNat`. -/
theorem bergeronConjecture_iff_int :
    BergeronConjecture ↔
      ∀ a b c d : ℤ, 1 ≤ a → a < b → b < c → c < d → a * d = b * c →
        ∀ a' b' c' d' : ℕ, (a' : ℤ) = a → (b' : ℤ) = b → (c' : ℤ) = c → (d' : ℤ) = d →
          PolyCoeffLe (QAnalogue.polyQBinom ℤ (a' + d') a') (QAnalogue.polyQBinom ℤ (b' + c') b') :=
  by
  constructor
  · intro h a b c d ha hab hbc hcd hmul a' b' c' d' ha' hb' hc' hd'
    subst ha' hb' hc' hd'
    exact h a' b' c' d' (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast hmul)
  · intro h a b c d ha hab hbc hcd hmul
    exact h a b c d (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast hmul)
      a b c d rfl rfl rfl rfl

/-- Schur positivity of a homogeneous degree-`n` symmetric polynomial over `ℤ` in alphabet `σ`:
all coordinates in the Schur basis `TauCeti.schurPolyBasis σ ℤ n` are nonnegative (equivalently,
it is a nonnegative integral linear combination of `TauCeti.schurPoly σ ℤ μ` for `μ ⊢ n`). -/
def IsSchurPositiveDiff (b c a d : ℕ) : Prop :=
  ∀ σ : Type, [Fintype σ] → [DecidableEq σ] →
    ∃ coeff : (a * d).Partition → ℕ,
      hsymmPlethysm σ ℤ b c - hsymmPlethysm σ ℤ a d =
        ∑ lam : (a * d).Partition, (coeff lam : ℤ) • TauCeti.schurPoly σ ℤ lam

/-- **Vessenes' conjecture**: for `1 ≤ a ≤ b < c ≤ d` with `a * d = b * c`, every partition `μ`
has `plethysmCoeff a d μ ≤ plethysmCoeff b c μ`, i.e. `(h_b ∘ h_c) - (h_a ∘ h_d)` is Schur
positive. -/
def VessenesConjecture : Prop :=
  ∀ a b c d : ℕ, 1 ≤ a → a ≤ b → b < c → c ≤ d → a * d = b * c →
    ∀ μ : YoungDiagram, plethysmCoeff a d μ ≤ plethysmCoeff b c μ

/-- Defining equation for `VessenesConjecture`. -/
theorem vessenesConjecture_def :
    VessenesConjecture ↔
      ∀ a b c d : ℕ, 1 ≤ a → a ≤ b → b < c → c ≤ d → a * d = b * c →
        ∀ μ : YoungDiagram, plethysmCoeff a d μ ≤ plethysmCoeff b c μ :=
  Iff.rfl

private theorem sub_hsymmPlethysm_mem {n b c a d m : ℕ} (h1 : b * c = m) (h2 : a * d = m) :
    hsymmPlethysm (Fin n) ℤ b c - hsymmPlethysm (Fin n) ℤ a d ∈
      TauCeti.symmetricHomogeneousSubmodule (Fin n) ℤ m := by
  refine Submodule.sub_mem _ ?_ ?_
  · rw [← h1]
    exact hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ b c
  · rw [← h2]
    exact hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ a d

private theorem schurPolyBasis_repr_hsymmPlethysm_of_eq {n d k m : ℕ} (hm : d * k = m)
    (lam : {ν : m.Partition // ν.parts.card ≤ Fintype.card (Fin n)}) :
    (TauCeti.schurPolyBasis (Fin n) ℤ m).repr
        ⟨hsymmPlethysm (Fin n) ℤ d k,
          hm ▸ hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ d k⟩ lam =
      (plethysmCoeff d k (YoungDiagram.ofPartition lam.1) : ℤ) := by
  subst hm
  have hcard : lam.1.parts.card ≤ n := by simpa only [Fintype.card_fin] using lam.2
  have hc := intCast_plethysmCoeff_eq_hsymmPlethysmSchurCoeff n d k ⟨lam.1, hcard⟩
  rw [hsymmPlethysmSchurCoeff_def] at hc
  rw [← hc]

/-- Bridge connecting `VessenesConjecture` to nonnegativity of the `schurPolyBasis` coordinates
of `hsymmPlethysm (Fin n) ℤ b c - hsymmPlethysm (Fin n) ℤ a d` across all variable counts `n`. -/
theorem vessenesConjecture_iff_schurBasis_nonneg :
    VessenesConjecture ↔
      ∀ (a b c d : ℕ), 1 ≤ a → a ≤ b → b < c → c ≤ d → (hmul : a * d = b * c) →
        ∀ n : ℕ,
          ∀ lam : {ν : (a * d).Partition // ν.parts.card ≤ Fintype.card (Fin n)},
            0 ≤ (TauCeti.schurPolyBasis (Fin n) ℤ (a * d)).repr
              ⟨hsymmPlethysm (Fin n) ℤ b c - hsymmPlethysm (Fin n) ℤ a d,
                Submodule.sub_mem _
                  (hmul ▸ hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ b c)
                  (hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ a d)⟩ lam := by
  constructor
  · intro hV a b c d ha hab hbc hcd hmul n lam
    have hsub :
        (⟨hsymmPlethysm (Fin n) ℤ b c - hsymmPlethysm (Fin n) ℤ a d,
          Submodule.sub_mem _
            (hmul ▸ hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ b c)
            (hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ a d)⟩ :
            TauCeti.symmetricHomogeneousSubmodule (Fin n) ℤ (a * d)) =
          ⟨hsymmPlethysm (Fin n) ℤ b c,
            hmul.symm ▸ hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ b c⟩ -
          ⟨hsymmPlethysm (Fin n) ℤ a d,
            hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ a d⟩ := rfl
    rw [hsub, map_sub, Finsupp.sub_apply,
      schurPolyBasis_repr_hsymmPlethysm_of_eq hmul.symm lam,
      schurPolyBasis_repr_hsymmPlethysm_of_eq rfl lam, sub_nonneg, Int.ofNat_le]
    exact hV a b c d ha hab hbc hcd hmul (YoungDiagram.ofPartition lam.1)
  · intro hB a b c d ha hab hbc hcd hmul μ
    by_cases hcard : μ.card = a * d
    · let lam : (a * d).Partition := μ.toPartition hcard
      have hof : YoungDiagram.ofPartition lam = μ := YoungDiagram.ofPartition_toPartition hcard
      have hlam_le : lam.parts.card ≤ Fintype.card (Fin (a * d)) := by
        simpa only [Fintype.card_fin] using lam.card_parts_le
      have hpos := hB a b c d ha hab hbc hcd hmul (a * d) ⟨lam, hlam_le⟩
      have hsub :
          (⟨hsymmPlethysm (Fin (a * d)) ℤ b c - hsymmPlethysm (Fin (a * d)) ℤ a d,
            Submodule.sub_mem _
              (hmul ▸ hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin (a * d)) ℤ b c)
              (hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin (a * d)) ℤ a d)⟩ :
              TauCeti.symmetricHomogeneousSubmodule (Fin (a * d)) ℤ (a * d)) =
            ⟨hsymmPlethysm (Fin (a * d)) ℤ b c,
              hmul.symm ▸ hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin (a * d)) ℤ b c⟩ -
            ⟨hsymmPlethysm (Fin (a * d)) ℤ a d,
              hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin (a * d)) ℤ a d⟩ := rfl
      rw [hsub, map_sub, Finsupp.sub_apply,
        schurPolyBasis_repr_hsymmPlethysm_of_eq hmul.symm ⟨lam, hlam_le⟩,
        schurPolyBasis_repr_hsymmPlethysm_of_eq rfl ⟨lam, hlam_le⟩, hof,
        sub_nonneg, Int.ofNat_le] at hpos
      exact hpos
    · rw [plethysmCoeff_eq_zero_of_card_ne hcard,
        plethysmCoeff_eq_zero_of_card_ne (hmul ▸ hcard)]

private theorem hsymmPlethysm_eq_sum_of_mul_eq (σ : Type*) [Fintype σ] [DecidableEq σ]
    {b c m : ℕ} (hm : b * c = m) :
    hsymmPlethysm σ ℤ b c =
      ∑ lam : m.Partition,
        (plethysmCoeff b c (YoungDiagram.ofPartition lam) : ℤ) •
          TauCeti.schurPoly σ ℤ lam := by
  subst hm
  exact hsymmPlethysm_eq_sum_plethysmCoeff_smul_schurPoly σ ℤ b c

/-- Explicit Schur-basis expansion of `hsymmPlethysm σ ℤ b c - hsymmPlethysm σ ℤ a d` when
`a * d = b * c`, connecting `VessenesConjecture` directly to `IsSchurPositiveDiff`. -/
theorem vessenesConjecture_iff_isSchurPositiveDiff :
    VessenesConjecture ↔
      ∀ a b c d : ℕ, 1 ≤ a → a ≤ b → b < c → c ≤ d → a * d = b * c →
        IsSchurPositiveDiff b c a d := by
  constructor
  · intro hV a b c d ha hab hbc hcd hmul σ _ _
    refine ⟨fun lam ↦ plethysmCoeff b c (YoungDiagram.ofPartition lam) -
      plethysmCoeff a d (YoungDiagram.ofPartition lam), ?_⟩
    rw [hsymmPlethysm_eq_sum_of_mul_eq σ hmul.symm,
      hsymmPlethysm_eq_sum_plethysmCoeff_smul_schurPoly σ ℤ a d,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    have hle := hV a b c d ha hab hbc hcd hmul (YoungDiagram.ofPartition lam)
    rw [← sub_smul, Nat.cast_sub hle]
  · intro hS
    rw [vessenesConjecture_iff_schurBasis_nonneg]
    intro a b c d ha hab hbc hcd hmul n lam
    obtain ⟨coeff, hcoeff⟩ := hS a b c d ha hab hbc hcd hmul (Fin n)
    have hrepr := TauCeti.schurPolyBasis_repr_of_coe_eq_sum
      (p := (⟨hsymmPlethysm (Fin n) ℤ b c - hsymmPlethysm (Fin n) ℤ a d,
        Submodule.sub_mem _
          (hmul ▸ hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ b c)
          (hsymmPlethysm_mem_symmetricHomogeneousSubmodule (Fin n) ℤ a d)⟩ :
          TauCeti.symmetricHomogeneousSubmodule (Fin n) ℤ (a * d)))
      hcoeff lam
    rw [hrepr]
    exact Int.natCast_nonneg _

/-- Evaluating the two-variable plethysm `hsymmPlethysm (Fin 2) R n k` at `(1, q)` yields the
Gaussian `q`-binomial coefficient `QAnalogue.qBinom q (n + k) k` over any commutative ring `R`. -/
theorem eval_hsymmPlethysm_fin_two_one_left {R : Type*} [CommRing R] (n k : ℕ) (q : R) :
    MvPolynomial.eval ![1, q] (hsymmPlethysm (Fin 2) R n k) =
      QAnalogue.qBinom q (n + k) k := by
  rw [hsymmPlethysm_fin_two_eq_sum_boxDiagram, map_sum]
  have hsum :
      ∑ lam : BoxDiagram n k,
          MvPolynomial.eval ![1, q]
            ((X 0 : MvPolynomial (Fin 2) R) ^ (n * k - lam.1.card) * X 1 ^ lam.1.card) =
        ∑ lam : BoxDiagram n k, q ^ lam.1.card := by
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp
  rw [hsum, YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom q n k, Nat.add_comm k n,
    ← QAnalogue.qBinom_sub_self q (Nat.le_add_right n k), Nat.add_sub_cancel_left]

/-- Polynomial specialization: `aeval ![1, Polynomial.X]` sends `hsymmPlethysm (Fin 2) ℤ n k`
to `QAnalogue.polyQBinom ℤ (n + k) k`. -/
theorem aeval_hsymmPlethysm_fin_two_one_X (n k : ℕ) :
    MvPolynomial.aeval ![1, (Polynomial.X : ℤ[X])] (hsymmPlethysm (Fin 2) ℤ n k) =
      QAnalogue.polyQBinom ℤ (n + k) k := by
  have hev :
      MvPolynomial.aeval ![1, (Polynomial.X : ℤ[X])] (hsymmPlethysm (Fin 2) ℤ n k) =
        MvPolynomial.eval ![1, (Polynomial.X : ℤ[X])]
          (hsymmPlethysm (Fin 2) ℤ[X] n k) := by
    rw [← map_hsymmPlethysm (R := ℤ) (S := ℤ[X]) (Int.castRingHom ℤ[X]) n k,
      MvPolynomial.aeval_def, MvPolynomial.eval_map]
    rfl
  rw [hev, eval_hsymmPlethysm_fin_two_one_left, QAnalogue.polyQBinom_def]

private theorem one_sub_X_mul_sum_Icc (r₁ r₀ : ℕ) (hle : r₁ ≤ r₀) :
    (1 - (Polynomial.X : ℤ[X])) * ∑ m ∈ Finset.Icc r₁ r₀, (Polynomial.X : ℤ[X]) ^ m =
      (Polynomial.X : ℤ[X]) ^ r₁ - (Polynomial.X : ℤ[X]) ^ (r₀ + 1) := by
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hshift :
      ∑ m ∈ Finset.Icc r₁ r₀, (Polynomial.X : ℤ[X]) * (Polynomial.X : ℤ[X]) ^ m =
        ∑ m ∈ Finset.Icc (r₁ + 1) (r₀ + 1), (Polynomial.X : ℤ[X]) ^ m := by
    refine Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Finset.mem_Icc.mp hm).1,
        Nat.succ_le_succ (Finset.mem_Icc.mp hm).2⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
        by have := Finset.mem_Icc.mp hj; omega⟩, by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun m _ ↦ by rw [pow_succ'])
  rw [hshift]
  have h1 :
      ∑ m ∈ Finset.Icc r₁ r₀, (Polynomial.X : ℤ[X]) ^ m =
        (Polynomial.X : ℤ[X]) ^ r₁ +
          ∑ m ∈ Finset.Icc (r₁ + 1) r₀, (Polynomial.X : ℤ[X]) ^ m := by
    have hins : Finset.Icc r₁ r₀ = insert r₁ (Finset.Icc (r₁ + 1) r₀) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert (by simp)]
  have h2 :
      ∑ m ∈ Finset.Icc (r₁ + 1) (r₀ + 1), (Polynomial.X : ℤ[X]) ^ m =
        (∑ m ∈ Finset.Icc (r₁ + 1) r₀, (Polynomial.X : ℤ[X]) ^ m) +
          (Polynomial.X : ℤ[X]) ^ (r₀ + 1) := by
    rw [Finset.sum_Icc_succ_top (by omega)]
  rw [h1, h2]
  ring

/-- Evaluating a two-variable Schur polynomial `schurPoly (Fin 2) ℤ μ` at `(1, X)` yields
`∑ m ∈ Finset.Icc r₁ r₀, X ^ m` when `μ` has at most `2` parts `(r₀, r₁)`, and `0` when `μ` has
more than `2` parts. -/
theorem aeval_schurPoly_fin_two_one_X_eq_sum_Icc {n : ℕ} (μ : n.Partition) :
    MvPolynomial.aeval ![1, (Polynomial.X : ℤ[X])] (TauCeti.schurPoly (Fin 2) ℤ μ) =
      if μ.parts.card ≤ 2 then
        ∑ m ∈ Finset.Icc ((YoungDiagram.ofPartition μ).rowLen 1)
          ((YoungDiagram.ofPartition μ).rowLen 0), (Polynomial.X : ℤ[X]) ^ m
      else 0 := by
  by_cases hμ : μ.parts.card ≤ 2
  · rw [ite_eq_left hμ]
    have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ 2 := by
      rwa [YoungDiagram.colLen_zero_ofPartition]
    have hbialt := TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) 2
      (YoungDiagram.ofPartition μ) hcol
    have hsym :
        TauCeti.schurPoly (Fin 2) ℤ μ =
          TauCeti.diagramSchurPoly 2 ℤ (YoungDiagram.ofPartition μ) := by
      rw [TauCeti.schurPoly_eq_rename]
      exact TauCeti.isSymmetric_diagramSchurPoly 2 ℤ (YoungDiagram.ofPartition μ)
        (Fintype.equivFin (Fin 2)).symm
    rw [hsym]
    have hap := congrArg (MvPolynomial.aeval ![1, (Polynomial.X : ℤ[X])]) hbialt
    rw [map_mul] at hap
    have halt0 :
        MvPolynomial.aeval ![1, (Polynomial.X : ℤ[X])]
            (TauCeti.alternant (Fin 2) ℤ (fun j : Fin 2 ↦ 2 - 1 - (j : ℕ))) =
          1 - (Polynomial.X : ℤ[X]) := by
      rw [TauCeti.alternant_def, Matrix.det_fin_two]
      simp
    have halt1 :
        MvPolynomial.aeval ![1, (Polynomial.X : ℤ[X])]
            (TauCeti.alternant (Fin 2) ℤ
              (fun j : Fin 2 ↦ (YoungDiagram.ofPartition μ).betaNumber 2 j)) =
          (Polynomial.X : ℤ[X]) ^ (YoungDiagram.ofPartition μ).rowLen 1 -
            (Polynomial.X : ℤ[X]) ^ ((YoungDiagram.ofPartition μ).rowLen 0 + 1) := by
      rw [TauCeti.alternant_def, Matrix.det_fin_two]
      simp [YoungDiagram.betaNumber_def]
    have hle : (YoungDiagram.ofPartition μ).rowLen 1 ≤ (YoungDiagram.ofPartition μ).rowLen 0 :=
      (YoungDiagram.ofPartition μ).rowLen_anti 0 1 (Nat.zero_le 1)
    rw [halt0, halt1, ← one_sub_X_mul_sum_Icc _ _ hle,
      mul_comm _ (1 - (Polynomial.X : ℤ[X]))] at hap
    have hne : (1 - (Polynomial.X : ℤ[X])) ≠ 0 := by
      intro h0
      have hc := congrArg (Polynomial.eval 0) h0
      simp at hc
    exact mul_left_cancel₀ hne hap
  · rw [ite_eq_right hμ, TauCeti.schurPoly_eq_zero_of_card_lt μ (by simpa using not_le.mp hμ),
      map_zero]

/-- Evaluating any two-variable Schur polynomial at `(1, X)` has nonnegative integer
coefficients. -/
theorem aeval_schurPoly_fin_two_one_X_coeff_nonneg {n : ℕ} (μ : n.Partition) :
    PolyCoeffLe 0
      (MvPolynomial.aeval ![1, (Polynomial.X : ℤ[X])] (TauCeti.schurPoly (Fin 2) ℤ μ)) := by
  rw [aeval_schurPoly_fin_two_one_X_eq_sum_Icc]
  split_ifs with hμ
  · refine polyCoeffLe_zero_sum _ _ fun m _ k ↦ ?_
    rw [Polynomial.coeff_zero, Polynomial.coeff_X_pow]
    split_ifs <;> omega
  · exact polyCoeffLe_refl 0

private theorem polyQBinom_add_comm (n k : ℕ) :
    QAnalogue.polyQBinom ℤ (n + k) n = QAnalogue.polyQBinom ℤ (n + k) k := by
  rw [QAnalogue.polyQBinom_def, QAnalogue.polyQBinom_def,
    ← QAnalogue.qBinom_sub_self (Polynomial.X : ℤ[X]) (Nat.le_add_left k n),
    Nat.add_sub_cancel_right]

/-- **Bergeron's implication**: Vessenes' conjecture implies Bergeron's conjecture. -/
theorem bergeronConjecture_of_vessenesConjecture (hV : VessenesConjecture) :
    BergeronConjecture := by
  intro a b c d ha hab hbc hcd hmul
  obtain ⟨coeff, hcoeff⟩ :=
    vessenesConjecture_iff_isSchurPositiveDiff.mp hV a b c d ha (le_of_lt hab) hbc
      (le_of_lt hcd) hmul (Fin 2)
  have hap := congrArg (MvPolynomial.aeval ![1, (Polynomial.X : ℤ[X])]) hcoeff
  rw [map_sub, aeval_hsymmPlethysm_fin_two_one_X, aeval_hsymmPlethysm_fin_two_one_X,
    ← polyQBinom_add_comm b c, ← polyQBinom_add_comm a d, map_sum] at hap
  have hnonneg :
      PolyCoeffLe 0
        (QAnalogue.polyQBinom ℤ (b + c) b - QAnalogue.polyQBinom ℤ (a + d) a) := by
    rw [hap]
    refine polyCoeffLe_zero_sum _ _ fun lam _ k ↦ ?_
    rw [map_zsmul, Polynomial.coeff_zero, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) (aeval_schurPoly_fin_two_one_X_coeff_nonneg lam k)
  intro k
  have hk := hnonneg k
  rw [Polynomial.coeff_zero, Polynomial.coeff_sub, sub_nonneg] at hk
  exact hk

/-- Evaluating a coefficient-wise inequality between Gaussian polynomials at `q = 1` gives the
corresponding inequality of binomial coefficients. -/
theorem choose_add_le_of_polyCoeffLe {a b c d : ℕ}
    (h : PolyCoeffLe (QAnalogue.polyQBinom ℤ (a + d) a) (QAnalogue.polyQBinom ℤ (b + c) b)) :
    (a + d).choose a ≤ (b + c).choose b := by
  let p := QAnalogue.polyQBinom ℤ (a + d) a
  let q := QAnalogue.polyQBinom ℤ (b + c) b
  let N := max p.natDegree q.natDegree + 1
  have hp_eval : p.eval 1 = ∑ k ∈ Finset.range N, p.coeff k := by
    rw [Polynomial.eval_eq_sum_range' (n := N)
      (lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _))]
    simp only [one_pow, mul_one]
  have hq_eval : q.eval 1 = ∑ k ∈ Finset.range N, q.coeff k := by
    rw [Polynomial.eval_eq_sum_range' (n := N)
      (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _))]
    simp only [one_pow, mul_one]
  have hle : p.eval 1 ≤ q.eval 1 := by
    rw [hp_eval, hq_eval]
    exact Finset.sum_le_sum fun k _ ↦ h k
  change (QAnalogue.polyQBinom ℤ (a + d) a).eval 1 ≤
    (QAnalogue.polyQBinom ℤ (b + c) b).eval 1 at hle
  rw [QAnalogue.polyQBinom_eval_one, QAnalogue.polyQBinom_eval_one, Int.ofNat_le] at hle
  exact hle

end Section1

/-! ### Section 2: Real-Top Binomial Coefficients and First Proof -/

section Section2

private theorem descPochhammer_eval_eq_prod_range (x : ℝ) (n : ℕ) :
    (descPochhammer ℝ n).eval x = ∏ i ∈ Finset.range n, (x - (i : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_eval, ih, Finset.prod_range_succ]

private theorem descPochhammer_smeval_eq_eval (x : ℝ) (n : ℕ) :
    (descPochhammer ℤ n).smeval x = (descPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, descPochhammer_succ_eval,
      Polynomial.smeval_sub, Polynomial.smeval_X, pow_one, Polynomial.smeval_natCast, pow_zero,
      nsmul_eq_mul, mul_one]

/-- For every `x : ℝ` and `n : ℕ`, `Ring.choose x n` equals `(descPochhammer ℝ n).eval x / n!`. -/
theorem ringChoose_eq_descPochhammer_div (x : ℝ) (n : ℕ) :
    Ring.choose x n = (descPochhammer ℝ n).eval x / (n.factorial : ℝ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, inv_mul_eq_div, descPochhammer_smeval_eq_eval]

private theorem ringChoose_eq_prod_range_div (x : ℝ) (n : ℕ) :
    Ring.choose x n = (∏ i ∈ Finset.range n, (x - (i : ℝ))) / (n.factorial : ℝ) := by
  rw [ringChoose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]

private theorem gamma_add_one_eq_prod_mul_gamma {x : ℝ} {n : ℕ} (hx : -1 < x - (n : ℝ)) :
    Real.Gamma (x + 1) =
      (∏ i ∈ Finset.range n, (x - (i : ℝ))) * Real.Gamma (x - (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx' : -1 < x - (n : ℝ) := by
      push_cast at hx
      linarith
    have hne : x - (n : ℝ) ≠ 0 := by
      push_cast at hx
      linarith
    have hgam :
        Real.Gamma (x - (n : ℝ) + 1) = (x - (n : ℝ)) * Real.Gamma (x - (n + 1 : ℕ) + 1) := by
      have harg2 : x - (n + 1 : ℕ) + 1 = x - (n : ℝ) := by
        push_cast
        ring
      rw [harg2, Real.Gamma_add_one hne]
    rw [ih hx', hgam, Finset.prod_range_succ]
    ring

/-- When `-1 < x - (n : ℝ)`, Euler's Gamma binomial `Real.gammaChoose x n` agrees with
`Ring.choose x n`. -/
theorem gammaChoose_eq_ringChoose_of_lt {x : ℝ} {n : ℕ} (hx : -1 < x - (n : ℝ)) :
    Real.gammaChoose x (n : ℝ) = Ring.choose x n := by
  rw [Real.gammaChoose_def, ringChoose_eq_prod_range_div, Real.Gamma_nat_eq_factorial,
    gamma_add_one_eq_prod_mul_gamma hx]
  have hgam_ne : Real.Gamma (x - (n : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hgam_ne, hfac_ne]

/-- Product ratio `f(β) = ∏_{i=1}^b (i + β a) / ∏_{i=1}^a (i + β b)`. -/
noncomputable def prodRatio (a b : ℕ) (β : ℝ) : ℝ :=
  (∏ i ∈ Finset.Icc 1 b, ((i : ℝ) + β * (a : ℝ))) /
    (∏ i ∈ Finset.Icc 1 a, ((i : ℝ) + β * (b : ℝ)))

/-- Defining equation for `prodRatio`. -/
theorem prodRatio_def (a b : ℕ) (β : ℝ) :
    prodRatio a b β =
      (∏ i ∈ Finset.Icc 1 b, ((i : ℝ) + β * (a : ℝ))) /
        (∏ i ∈ Finset.Icc 1 a, ((i : ℝ) + β * (b : ℝ))) :=
  rfl

/-- Binomial ratio `R(a, b, β) = choose(b + β a, b) / choose(a + β b, a)`. -/
noncomputable def binomRatio (a b : ℕ) (β : ℝ) : ℝ :=
  Ring.choose ((b : ℝ) + β * (a : ℝ)) b / Ring.choose ((a : ℝ) + β * (b : ℝ)) a

/-- Defining equation for `binomRatio`. -/
theorem binomRatio_def (a b : ℕ) (β : ℝ) :
    binomRatio a b β =
      Ring.choose ((b : ℝ) + β * (a : ℝ)) b / Ring.choose ((a : ℝ) + β * (b : ℝ)) a :=
  rfl

/-- Auxiliary quadratic `g(β) = (β + 1)(β b + 1) - β a - b`. -/
noncomputable def auxQuad (a b : ℕ) (β : ℝ) : ℝ :=
  (β + 1) * (β * (b : ℝ) + 1) - β * (a : ℝ) - (b : ℝ)

/-- Defining equation for `auxQuad`. -/
theorem auxQuad_def (a b : ℕ) (β : ℝ) :
    auxQuad a b β = (β + 1) * (β * (b : ℝ) + 1) - β * (a : ℝ) - (b : ℝ) :=
  rfl

private theorem prod_range_sub_eq_prod_Icc (n : ℕ) (y : ℝ) :
    ∏ i ∈ Finset.range n, ((n : ℝ) + y - (i : ℝ)) =
      ∏ i ∈ Finset.Icc 1 n, ((i : ℝ) + y) := by
  refine Finset.prod_bij (fun i _ ↦ n - i)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hi; omega, Nat.sub_le n i⟩)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have h1 := Finset.mem_range.mp hi₁
      have h2 := Finset.mem_range.mp hi₂
      omega)
    (fun j hj ↦ ⟨n - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega), by
      have := Finset.mem_Icc.mp hj; omega⟩)
    (fun i hi ↦ by
      have h1 := Finset.mem_range.mp hi
      rw [Nat.cast_sub h1.le]
      ring)

private theorem ringChoose_add_mul_eq_prod_Icc (a b : ℕ) (β : ℝ) :
    Ring.choose ((b : ℝ) + β * (a : ℝ)) b =
      (∏ i ∈ Finset.Icc 1 b, ((i : ℝ) + β * (a : ℝ))) / (b.factorial : ℝ) := by
  rw [ringChoose_eq_prod_range_div, prod_range_sub_eq_prod_Icc]

/-- Relation `R(a, b, β) = (a! / b!) * f(β)`. -/
theorem binomRatio_eq_factorial_div_mul_prodRatio (a b : ℕ) (β : ℝ) :
    binomRatio a b β = ((a.factorial : ℝ) / (b.factorial : ℝ)) * prodRatio a b β := by
  rw [binomRatio_def, prodRatio_def, ringChoose_add_mul_eq_prod_Icc a b β,
    ringChoose_add_mul_eq_prod_Icc b a β, div_div_div_eq, mul_div_mul_comm]
  ring

/-- Normalization `R(a, b, 1) = 1`. -/
theorem binomRatio_one (a b : ℕ) : binomRatio a b 1 = 1 := by
  rw [binomRatio_def, one_mul, one_mul]
  have h1 : Ring.choose ((b : ℝ) + (a : ℝ)) b = ((b + a).choose b : ℝ) := by
    rw [← Nat.cast_add, Ring.choose_natCast]
  have h2 : Ring.choose ((a : ℝ) + (b : ℝ)) a = ((a + b).choose a : ℝ) := by
    rw [← Nat.cast_add, Ring.choose_natCast]
  have hsym : (b + a).choose b = (a + b).choose a := by
    rw [Nat.add_comm b a, Nat.choose_symm_add]
  have hpos : 0 < ((a + b).choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  rw [h1, h2, hsym, div_self hpos.ne']

/-- Positivity of `prodRatio a b β` for `0 ≤ β`. -/
theorem prodRatio_pos (a b : ℕ) {β : ℝ} (hβ : 0 ≤ β) : 0 < prodRatio a b β := by
  rw [prodRatio_def]
  refine div_pos (Finset.prod_pos fun i hi ↦ ?_) (Finset.prod_pos fun i hi ↦ ?_)
  · have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hnonneg : 0 ≤ β * (a : ℝ) := mul_nonneg hβ (Nat.cast_nonneg a)
    linarith
  · have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hnonneg : 0 ≤ β * (b : ℝ) := mul_nonneg hβ (Nat.cast_nonneg b)
    linarith

/-- Positivity of `Ring.choose ((a : ℝ) + β * (b : ℝ)) a` for `0 ≤ β`. -/
theorem ringChoose_add_mul_pos (a b : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 < Ring.choose ((a : ℝ) + β * (b : ℝ)) a := by
  rw [ringChoose_add_mul_eq_prod_Icc]
  refine div_pos (Finset.prod_pos fun i hi ↦ ?_) (Nat.cast_pos.mpr (Nat.factorial_pos a))
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  have hnonneg : 0 ≤ β * (b : ℝ) := mul_nonneg hβ (Nat.cast_nonneg b)
  linarith

/-- Evaluation `g(1) = b - a + 2`. -/
theorem auxQuad_one (a b : ℕ) : auxQuad a b 1 = (b : ℝ) - (a : ℝ) + 2 := by
  rw [auxQuad_def]
  ring

/-- Derivative of `auxQuad a b` at `β`: `g'(β) = 2 β b + b - a + 1`. -/
theorem hasDerivAt_auxQuad (a b : ℕ) (β : ℝ) :
    HasDerivAt (auxQuad a b) (2 * β * (b : ℝ) + (b : ℝ) - (a : ℝ) + 1) β := by
  have hfn : auxQuad a b = fun x ↦ (x + 1) * (x * (b : ℝ) + 1) - x * (a : ℝ) - (b : ℝ) := rfl
  rw [hfn]
  have h1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 β := (hasDerivAt_id β).add_const 1
  have h2 : HasDerivAt (fun x : ℝ ↦ x * (b : ℝ) + 1) (b : ℝ) β := by
    simpa using ((hasDerivAt_id β).mul_const (b : ℝ)).add_const 1
  have h3 : HasDerivAt (fun x : ℝ ↦ x * (a : ℝ)) (a : ℝ) β := by
    simpa using (hasDerivAt_id β).mul_const (a : ℝ)
  convert ((h1.mul h2).sub h3).sub_const (b : ℝ) using 1
  ring

/-- Strict positivity of `auxQuad a b β` for `a < b` and `1 ≤ β`. -/
theorem auxQuad_pos {a b : ℕ} (hab : a < b) {β : ℝ} (hβ : 1 ≤ β) : 0 < auxQuad a b β := by
  rw [auxQuad_def]
  have hab_real : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hlin : (b : ℝ) - (a : ℝ) + 2 > 0 := by linarith
  have hdecomp :
      (β + 1) * (β * (b : ℝ) + 1) - β * (a : ℝ) - (b : ℝ) =
        (β - 1) * ((β + 2) * (b : ℝ) - (a : ℝ) + 1) + ((b : ℝ) - (a : ℝ) + 2) := by
    ring
  rw [hdecomp]
  have h1 : 0 ≤ (β - 1) * ((β + 2) * (b : ℝ) - (a : ℝ) + 1) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith
  linarith

private theorem log_prodRatio_eq_sum_sub_sum (a b : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.log (prodRatio a b x) =
      (∑ i ∈ Finset.Icc 1 b, Real.log ((i : ℝ) + x * (a : ℝ))) -
        ∑ i ∈ Finset.Icc 1 a, Real.log ((i : ℝ) + x * (b : ℝ)) := by
  have hnum :
      ∀ i ∈ Finset.Icc 1 b, ((i : ℝ) + x * (a : ℝ)) ≠ 0 := fun i hi ↦ by
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hxa : 0 ≤ x * (a : ℝ) := mul_nonneg hx.le (Nat.cast_nonneg a)
    linarith
  have hden :
      ∀ i ∈ Finset.Icc 1 a, ((i : ℝ) + x * (b : ℝ)) ≠ 0 := fun i hi ↦ by
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg hx.le (Nat.cast_nonneg b)
    linarith
  have hnum_pos : 0 < ∏ i ∈ Finset.Icc 1 b, ((i : ℝ) + x * (a : ℝ)) :=
    Finset.prod_pos fun i hi ↦ by
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      have hxa : 0 ≤ x * (a : ℝ) := mul_nonneg hx.le (Nat.cast_nonneg a)
      linarith
  have hden_pos : 0 < ∏ i ∈ Finset.Icc 1 a, ((i : ℝ) + x * (b : ℝ)) :=
    Finset.prod_pos fun i hi ↦ by
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      have hxb : 0 ≤ x * (b : ℝ) := mul_nonneg hx.le (Nat.cast_nonneg b)
      linarith
  rw [prodRatio_def, Real.log_div hnum_pos.ne' hden_pos.ne', Real.log_prod hnum,
    Real.log_prod hden]

/-- Exact derivative of `β ↦ Real.log (prodRatio a b β)` for `0 < β`. -/
theorem hasDerivAt_log_prodRatio {a b : ℕ} (hab : a < b) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun x ↦ Real.log (prodRatio a b x))
      ((∑ i ∈ Finset.Icc (a + 1) b, (a : ℝ) / ((i : ℝ) + β * (a : ℝ))) -
        ((b : ℝ) - (a : ℝ)) *
          ∑ i ∈ Finset.Icc 1 a, (i : ℝ) / (((i : ℝ) + β * (a : ℝ)) * ((i : ℝ) + β * (b : ℝ))))
      β := by
  let S : ℝ → ℝ := fun x ↦
    (∑ i ∈ Finset.Icc 1 b, Real.log ((i : ℝ) + x * (a : ℝ))) -
      ∑ i ∈ Finset.Icc 1 a, Real.log ((i : ℝ) + x * (b : ℝ))
  have hS1 :
      HasDerivAt (fun x ↦ ∑ i ∈ Finset.Icc 1 b, Real.log ((i : ℝ) + x * (a : ℝ)))
        (∑ i ∈ Finset.Icc 1 b, (a : ℝ) / ((i : ℝ) + β * (a : ℝ))) β := by
    rw [show (fun x ↦ ∑ i ∈ Finset.Icc 1 b, Real.log ((i : ℝ) + x * (a : ℝ))) =
        ∑ i ∈ Finset.Icc 1 b, fun x ↦ Real.log ((i : ℝ) + x * (a : ℝ)) by funext x; simp]
    refine HasDerivAt.sum fun i hi ↦ ?_
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hne : (i : ℝ) + β * (a : ℝ) ≠ 0 := by
      have : 0 ≤ β * (a : ℝ) := mul_nonneg hβ.le (Nat.cast_nonneg a)
      linarith
    have hlin : HasDerivAt (fun x : ℝ ↦ (i : ℝ) + x * (a : ℝ)) (a : ℝ) β := by
      simpa using ((hasDerivAt_id β).mul_const (a : ℝ)).const_add (i : ℝ)
    simpa [div_eq_mul_inv] using hlin.log hne
  have hS2 :
      HasDerivAt (fun x ↦ ∑ i ∈ Finset.Icc 1 a, Real.log ((i : ℝ) + x * (b : ℝ)))
        (∑ i ∈ Finset.Icc 1 a, (b : ℝ) / ((i : ℝ) + β * (b : ℝ))) β := by
    rw [show (fun x ↦ ∑ i ∈ Finset.Icc 1 a, Real.log ((i : ℝ) + x * (b : ℝ))) =
        ∑ i ∈ Finset.Icc 1 a, fun x ↦ Real.log ((i : ℝ) + x * (b : ℝ)) by funext x; simp]
    refine HasDerivAt.sum fun i hi ↦ ?_
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hne : (i : ℝ) + β * (b : ℝ) ≠ 0 := by
      have : 0 ≤ β * (b : ℝ) := mul_nonneg hβ.le (Nat.cast_nonneg b)
      linarith
    have hlin : HasDerivAt (fun x : ℝ ↦ (i : ℝ) + x * (b : ℝ)) (b : ℝ) β := by
      simpa using ((hasDerivAt_id β).mul_const (b : ℝ)).const_add (i : ℝ)
    simpa [div_eq_mul_inv] using hlin.log hne
  have hS : HasDerivAt S
      ((∑ i ∈ Finset.Icc 1 b, (a : ℝ) / ((i : ℝ) + β * (a : ℝ))) -
        ∑ i ∈ Finset.Icc 1 a, (b : ℝ) / ((i : ℝ) + β * (b : ℝ))) β :=
    hS1.sub hS2
  have hev : (fun x ↦ Real.log (prodRatio a b x)) =ᶠ[nhds β] S := by
    filter_upwards [Ioi_mem_nhds hβ] with x hx
    exact log_prodRatio_eq_sum_sub_sum a b hx
  have hderiv_raw := hS.congr_of_eventuallyEq hev
  have hsplit : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2
    omega
  have halg :
      (∑ i ∈ Finset.Icc 1 b, (a : ℝ) / ((i : ℝ) + β * (a : ℝ))) -
          ∑ i ∈ Finset.Icc 1 a, (b : ℝ) / ((i : ℝ) + β * (b : ℝ)) =
        (∑ i ∈ Finset.Icc (a + 1) b, (a : ℝ) / ((i : ℝ) + β * (a : ℝ))) -
          ((b : ℝ) - (a : ℝ)) *
            ∑ i ∈ Finset.Icc 1 a,
              (i : ℝ) / (((i : ℝ) + β * (a : ℝ)) * ((i : ℝ) + β * (b : ℝ))) := by
    rw [hsplit, Finset.sum_union hdisj, add_comm (∑ i ∈ Finset.Icc 1 a, _), add_sub_assoc,
      Finset.mul_sum, ← Finset.sum_sub_distrib, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have ha_ne : (i : ℝ) + β * (a : ℝ) ≠ 0 := by
      have : 0 ≤ β * (a : ℝ) := mul_nonneg hβ.le (Nat.cast_nonneg a)
      linarith
    have hb_ne : (i : ℝ) + β * (b : ℝ) ≠ 0 := by
      have : 0 ≤ β * (b : ℝ) := mul_nonneg hβ.le (Nat.cast_nonneg b)
      linarith
    rw [div_sub_div _ _ ha_ne hb_ne, mul_div_assoc', ← neg_div]
    congr 1
    ring
  rwa [halg] at hderiv_raw

/-- Exact logarithmic derivative identity for `prodRatio a b` at `β > 0`. -/
theorem deriv_log_prodRatio {a b : ℕ} (hab : a < b) {β : ℝ} (hβ : 0 < β) :
    deriv (fun x ↦ Real.log (prodRatio a b x)) β =
      (∑ i ∈ Finset.Icc (a + 1) b, (a : ℝ) / ((i : ℝ) + β * (a : ℝ))) -
        ((b : ℝ) - (a : ℝ)) *
          ∑ i ∈ Finset.Icc 1 a, (i : ℝ) / (((i : ℝ) + β * (a : ℝ)) * ((i : ℝ) + β * (b : ℝ))) :=
  (hasDerivAt_log_prodRatio hab hβ).deriv

/-- Explicit lower bound for the logarithmic derivative of `prodRatio a b` for `0 < β`. -/
theorem deriv_log_prodRatio_ge {a b : ℕ} (hab : a < b) {β : ℝ} (hβ : 0 < β) :
    (a : ℝ) * ((b : ℝ) - (a : ℝ)) * auxQuad a b β /
        (((b : ℝ) + β * (a : ℝ)) * (β + 1) * (1 + β * (b : ℝ))) ≤
      deriv (fun x ↦ Real.log (prodRatio a b x)) β := by
  rw [deriv_log_prodRatio hab hβ]
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hba : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.le
    linarith
  have h1 :
      (a : ℝ) * ((b : ℝ) - (a : ℝ)) / ((b : ℝ) + β * (a : ℝ)) ≤
        ∑ i ∈ Finset.Icc (a + 1) b, (a : ℝ) / ((i : ℝ) + β * (a : ℝ)) := by
    have hcard : ((Finset.Icc (a + 1) b).card : ℝ) = (b : ℝ) - (a : ℝ) := by
      rw [Nat.card_Icc, show b + 1 - (a + 1) = b - a by omega, Nat.cast_sub hab.le]
    have hterm :
        ∀ i ∈ Finset.Icc (a + 1) b,
          (a : ℝ) / ((b : ℝ) + β * (a : ℝ)) ≤ (a : ℝ) / ((i : ℝ) + β * (a : ℝ)) := by
      intro i hi
      have hib : (i : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by
        have := (Finset.mem_Icc.mp hi).1
        exact_mod_cast (by omega : 1 ≤ i)
      have hipos : 0 < (i : ℝ) + β * (a : ℝ) := by
        have : 0 ≤ β * (a : ℝ) := mul_nonneg hβ.le ha0
        linarith
      exact div_le_div_of_nonneg_left ha0 hipos (by linarith)
    calc
      (a : ℝ) * ((b : ℝ) - (a : ℝ)) / ((b : ℝ) + β * (a : ℝ))
        = ∑ _i ∈ Finset.Icc (a + 1) b, (a : ℝ) / ((b : ℝ) + β * (a : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          ring
      _ ≤ ∑ i ∈ Finset.Icc (a + 1) b, (a : ℝ) / ((i : ℝ) + β * (a : ℝ)) :=
          Finset.sum_le_sum hterm
  have h2 :
      ∑ i ∈ Finset.Icc 1 a, (i : ℝ) / (((i : ℝ) + β * (a : ℝ)) * ((i : ℝ) + β * (b : ℝ))) ≤
        (a : ℝ) / ((β + 1) * (1 + β * (b : ℝ))) := by
    have hcard : ((Finset.Icc 1 a).card : ℝ) = (a : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hterm :
        ∀ i ∈ Finset.Icc 1 a,
          (i : ℝ) / (((i : ℝ) + β * (a : ℝ)) * ((i : ℝ) + β * (b : ℝ))) ≤
            1 / ((β + 1) * (1 + β * (b : ℝ))) := by
      intro i hi
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      have hia : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
      have hpa : 0 < (i : ℝ) + β * (a : ℝ) := by
        have : 0 ≤ β * (a : ℝ) := mul_nonneg hβ.le ha0
        linarith
      have hpb : 0 < (i : ℝ) + β * (b : ℝ) := by
        have : 0 ≤ β * (b : ℝ) := mul_nonneg hβ.le hb0
        linarith
      have hpb1 : 0 < 1 + β * (b : ℝ) := by
        have : 0 ≤ β * (b : ℝ) := mul_nonneg hβ.le hb0
        linarith
      have hle1 : (i : ℝ) / ((i : ℝ) + β * (a : ℝ)) ≤ 1 / (β + 1) := by
        rw [div_le_div_iff₀ hpa (by linarith)]
        nlinarith
      have hle2 : 1 / ((i : ℝ) + β * (b : ℝ)) ≤ 1 / (1 + β * (b : ℝ)) :=
        one_div_le_one_div_of_le hpb1 (by linarith)
      calc
        (i : ℝ) / (((i : ℝ) + β * (a : ℝ)) * ((i : ℝ) + β * (b : ℝ)))
          = ((i : ℝ) / ((i : ℝ) + β * (a : ℝ))) * (1 / ((i : ℝ) + β * (b : ℝ))) := by
            rw [div_mul_div_comm, mul_one]
        _ ≤ (1 / (β + 1)) * (1 / (1 + β * (b : ℝ))) :=
            mul_le_mul hle1 hle2 (by positivity) (by positivity)
        _ = 1 / ((β + 1) * (1 + β * (b : ℝ))) := by rw [one_div_mul_one_div]
    calc
      ∑ i ∈ Finset.Icc 1 a, (i : ℝ) / (((i : ℝ) + β * (a : ℝ)) * ((i : ℝ) + β * (b : ℝ)))
        ≤ ∑ _i ∈ Finset.Icc 1 a, 1 / ((β + 1) * (1 + β * (b : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (a : ℝ) / ((β + 1) * (1 + β * (b : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          ring
  have h2' := mul_le_mul_of_nonneg_left h2 hba
  have halg :
      (a : ℝ) * ((b : ℝ) - (a : ℝ)) / ((b : ℝ) + β * (a : ℝ)) -
          ((b : ℝ) - (a : ℝ)) * ((a : ℝ) / ((β + 1) * (1 + β * (b : ℝ)))) =
        (a : ℝ) * ((b : ℝ) - (a : ℝ)) * auxQuad a b β /
          (((b : ℝ) + β * (a : ℝ)) * (β + 1) * (1 + β * (b : ℝ))) := by
    rw [auxQuad_def]
    have hpos1 : (b : ℝ) + β * (a : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
      have : 0 ≤ β * (a : ℝ) := mul_nonneg hβ.le ha0
      linarith
    have hpos2 : β + 1 ≠ 0 := by linarith
    have hpos3 : 1 + β * (b : ℝ) ≠ 0 := by
      have : 0 ≤ β * (b : ℝ) := mul_nonneg hβ.le hb0
      linarith
    rw [mul_div_assoc', div_sub_div _ _ hpos1 (mul_ne_zero hpos2 hpos3),
      div_eq_div_iff (mul_ne_zero hpos1 (mul_ne_zero hpos2 hpos3))
        (mul_ne_zero (mul_ne_zero hpos1 hpos2) hpos3)]
    ring
  linarith

/-- Strict positivity of the logarithmic derivative of `prodRatio a b` for `1 ≤ β`. -/
theorem deriv_log_prodRatio_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) {β : ℝ} (hβ : 1 ≤ β) :
    0 < deriv (fun x ↦ Real.log (prodRatio a b x)) β := by
  have hβpos : 0 < β := by linarith
  have hbound := deriv_log_prodRatio_ge hab hβpos
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by
    have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith
  have haux := auxQuad_pos hab hβ
  have hden : 0 < ((b : ℝ) + β * (a : ℝ)) * (β + 1) * (1 + β * (b : ℝ)) := by positivity
  have hfrac :
      0 < (a : ℝ) * ((b : ℝ) - (a : ℝ)) * auxQuad a b β /
        (((b : ℝ) + β * (a : ℝ)) * (β + 1) * (1 + β * (b : ℝ))) :=
    div_pos (mul_pos (mul_pos ha_pos hba_pos) haux) hden
  linarith

/-- Strict monotonicity of `prodRatio a b` on `[1, ∞)` for `1 ≤ a < b`. -/
theorem strictMonoOn_prodRatio {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    StrictMonoOn (prodRatio a b) (Set.Ici 1) := by
  have hlog_mono : StrictMonoOn (fun x ↦ Real.log (prodRatio a b x)) (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
    · intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      exact (hasDerivAt_log_prodRatio hab hxpos).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact deriv_log_prodRatio_pos ha hab hx.le
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have h1 : 0 < prodRatio a b β₁ := prodRatio_pos a b (by linarith [Set.mem_Ici.mp hβ₁])
  have h2 : 0 < prodRatio a b β₂ := prodRatio_pos a b (by linarith [Set.mem_Ici.mp hβ₂])
  exact (Real.log_lt_log_iff h1 h2).mp (hlog_mono hβ₁ hβ₂ hlt)

/-- Strict monotonicity of `binomRatio a b` on `[1, ∞)` for `1 ≤ a < b`. -/
theorem strictMonoOn_binomRatio {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    StrictMonoOn (binomRatio a b) (Set.Ici 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  rw [binomRatio_eq_factorial_div_mul_prodRatio, binomRatio_eq_factorial_div_mul_prodRatio]
  have hfac : 0 < (a.factorial : ℝ) / (b.factorial : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos a)) (Nat.cast_pos.mpr (Nat.factorial_pos b))
  exact mul_lt_mul_of_pos_left (strictMonoOn_prodRatio ha hab hβ₁ hβ₂ hlt) hfac

/-- **Strict real-top binomial inequality**: for `1 ≤ a < b` and `1 < β`,
`binom(a + β b, a) < binom(b + β a, b)`. -/
theorem real_choose_add_mul_gt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) {β : ℝ} (hβ : 1 < β) :
    Ring.choose ((a : ℝ) + β * (b : ℝ)) a < Ring.choose ((b : ℝ) + β * (a : ℝ)) b := by
  have hmono := strictMonoOn_binomRatio ha hab (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hβ.le) hβ
  rw [binomRatio_one, binomRatio_def,
    lt_div_iff₀ (ringChoose_add_mul_pos a b (by linarith)), one_mul] at hmono
  exact hmono

/-- **Real-top binomial inequality**: for `1 ≤ a < b` and `1 ≤ β`,
`binom(a + β b, a) ≤ binom(b + β a, b)`. -/
theorem real_choose_add_mul_ge {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) {β : ℝ} (hβ : 1 ≤ β) :
    Ring.choose ((a : ℝ) + β * (b : ℝ)) a ≤ Ring.choose ((b : ℝ) + β * (a : ℝ)) b := by
  rcases eq_or_lt_of_le hβ with rfl | hgt
  · have h1 : Ring.choose ((a : ℝ) + 1 * (b : ℝ)) a = ((a + b).choose a : ℝ) := by
      rw [one_mul, ← Nat.cast_add, Ring.choose_natCast]
    have h2 : Ring.choose ((b : ℝ) + 1 * (a : ℝ)) b = ((b + a).choose b : ℝ) := by
      rw [one_mul, ← Nat.cast_add, Ring.choose_natCast]
    rw [h1, h2, Nat.add_comm b a, Nat.choose_symm_add]
  · exact (real_choose_add_mul_gt ha hab hgt).le

/-- Gamma-binomial version of the real-top inequality for `1 ≤ a < b` and `1 ≤ β`. -/
theorem gammaChoose_add_mul_ge {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) {β : ℝ} (hβ : 1 ≤ β) :
    Real.gammaChoose ((a : ℝ) + β * (b : ℝ)) (a : ℝ) ≤
      Real.gammaChoose ((b : ℝ) + β * (a : ℝ)) (b : ℝ) := by
  have h1 : -1 < ((a : ℝ) + β * (b : ℝ)) - (a : ℝ) := by
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have : 0 ≤ β * (b : ℝ) := mul_nonneg (by linarith) hb
    linarith
  have h2 : -1 < ((b : ℝ) + β * (a : ℝ)) - (b : ℝ) := by
    have ha' : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have : 0 ≤ β * (a : ℝ) := mul_nonneg (by linarith) ha'
    linarith
  rw [gammaChoose_eq_ringChoose_of_lt h1, gammaChoose_eq_ringChoose_of_lt h2]
  exact real_choose_add_mul_ge ha hab hβ

/-- Integer-binder Gamma-binomial version of the real-top inequality (with zero `Int.toNat`). -/
theorem int_real_choose_add_mul_ge {a b : ℤ} (ha : 1 ≤ a) (hab : a < b) {β : ℝ} (hβ : 1 ≤ β) :
    Real.gammaChoose ((a : ℝ) + β * (b : ℝ)) (a : ℝ) ≤
      Real.gammaChoose ((b : ℝ) + β * (a : ℝ)) (b : ℝ) := by
  lift a to ℕ using by omega
  lift b to ℕ using by omega
  simpa using gammaChoose_add_mul_ge (by omega) (by omega) hβ

/-- **Real-top Chu--Vandermonde identity**:
`binom(x + y, n) = ∑ k = 0..n, binom(x, k) * binom(y, n - k)`. -/
theorem real_choose_add_eq_sum (x y : ℝ) (n : ℕ) :
    Ring.choose (x + y) n =
      ∑ k ∈ Finset.range (n + 1), Ring.choose x k * Ring.choose y (n - k) := by
  rw [Ring.add_choose_eq n (Commute.all x y), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- **Strict `q = 1` case of Bergeron's inequality**: for integers `1 ≤ a < b < c` and `d` with
`a * d = b * c`, `(a + d).choose a < (b + c).choose b` (in particular whenever `c < d`). -/
theorem choose_add_gt_of_mul_eq {a b c d : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hmul : a * d = b * c) :
    (a + d).choose a < (b + c).choose b := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hac_lt : (a : ℝ) < (c : ℝ) := by exact_mod_cast (hab.trans hbc)
  have hβ : 1 < (c : ℝ) / (a : ℝ) := (one_lt_div ha_pos).mpr hac_lt
  have hreal := real_choose_add_mul_gt ha hab hβ
  have h1 : (a : ℝ) + ((c : ℝ) / (a : ℝ)) * (b : ℝ) = ((a + d : ℕ) : ℝ) := by
    have hmul_real : (a : ℝ) * (d : ℝ) = (b : ℝ) * (c : ℝ) := by exact_mod_cast hmul
    push_cast
    field_simp [ha_pos.ne']
    linarith
  have h2 : (b : ℝ) + ((c : ℝ) / (a : ℝ)) * (a : ℝ) = ((b + c : ℕ) : ℝ) := by
    push_cast
    field_simp [ha_pos.ne']
  rw [h1, h2, Ring.choose_natCast, Ring.choose_natCast] at hreal
  exact_mod_cast hreal

/-- **`q = 1` case of Bergeron's inequality**: for integers `1 ≤ a < b < c < d` with
`a * d = b * c`, `(a + d).choose a ≤ (b + c).choose b`. -/
theorem choose_add_ge_of_mul_eq {a b c d : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hmul : a * d = b * c) :
    (a + d).choose a ≤ (b + c).choose b := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans ha_pos (by exact_mod_cast hab)
  have hβ : 1 ≤ (d : ℝ) / (b : ℝ) := by
    have hbd : (b : ℝ) < (d : ℝ) := by exact_mod_cast (hbc.trans hcd)
    exact ((one_lt_div hb_pos).mpr hbd).le
  have hreal := real_choose_add_mul_ge ha hab hβ
  have h1 : (a : ℝ) + ((d : ℝ) / (b : ℝ)) * (b : ℝ) = ((a + d : ℕ) : ℝ) := by
    push_cast
    field_simp [hb_pos.ne']
  have h2 : (b : ℝ) + ((d : ℝ) / (b : ℝ)) * (a : ℝ) = ((b + c : ℕ) : ℝ) := by
    have hmul_real : (a : ℝ) * (d : ℝ) = (b : ℝ) * (c : ℝ) := by exact_mod_cast hmul
    push_cast
    field_simp [hb_pos.ne']
    linarith
  rw [h1, h2, Ring.choose_natCast, Ring.choose_natCast] at hreal
  exact_mod_cast hreal

/-- Integer-binder Gamma-binomial version of the `q = 1` inequality (with zero `Int.toNat`). -/
theorem int_choose_add_ge_of_mul_eq {a b c d : ℤ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hmul : a * d = b * c) :
    Real.gammaChoose ((a + d : ℤ) : ℝ) (a : ℝ) ≤ Real.gammaChoose ((b + c : ℤ) : ℝ) (b : ℝ) := by
  lift a to ℕ using by omega
  lift b to ℕ using by omega
  lift c to ℕ using by omega
  lift d to ℕ using by omega
  have h1 : (((a : ℤ) + (d : ℤ) : ℤ) : ℝ) = ((a + d : ℕ) : ℝ) := by push_cast; ring
  have h2 : (((b : ℤ) + (c : ℤ) : ℤ) : ℝ) = ((b + c : ℕ) : ℝ) := by push_cast; ring
  simp only [h1, h2, Int.cast_natCast, Real.gammaChoose_natCast]
  exact_mod_cast choose_add_ge_of_mul_eq (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast hmul)

/-- Number of Young diagrams fitting in a `b × c` box is `(b + c).choose b`. -/
theorem card_boxDiagram (b c : ℕ) :
    Fintype.card (YoungDiagram.BoxDiagram b c) = (b + c).choose b := by
  have h := YoungDiagram.BoxDiagram.sum_pow_card_eq_qBinom (1 : ℤ) b c
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    QAnalogue.qBinom_one_left] at h
  rw [Nat.add_comm c b] at h
  exact Int.ofNat.inj h

/-- **Box-partition heuristic corollary**: if `1 ≤ a < b < c < d` with `a * d = b * c`, then
there are at most as many Young diagrams fitting inside `a × d` as inside `b × c`. -/
theorem card_boxDiagram_ge_of_mul_eq {a b c d : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hmul : a * d = b * c) :
    Fintype.card (YoungDiagram.BoxDiagram a d) ≤ Fintype.card (YoungDiagram.BoxDiagram b c) := by
  rw [card_boxDiagram a d, card_boxDiagram b c]
  exact choose_add_ge_of_mul_eq ha hab hbc hcd hmul

end Section2

end Papers.arxiv_2607_04050
