module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.BicomplexFoxWright
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.Racah

/-!
# Bicomplex Fox–Wright Special-Case Reductions and Entireness (Remarks 3–5, Corollary 1)

Formalizes Section 3 Remarks 3–5 and Corollary 1 of Bera, Das, and Banerjee (`arXiv:2602.23764v1`,
`main.tex` lines 450–475) on `Multicomplex ℝ 2` (`Bicomplex`) and `Multicomplex.multiperplex ℝ 2`
(`Hyperbolic`) under standard Lean axioms: `bicomplexHypergeometric` (${}_mF_n$) and Theorem 1
convergence agreement (`bicomplexFoxWright_eq_hypergeometric_of_one`), `bicomplexMittagLeffler`
(`bicomplexFoxWright_one_one_eq_mittagLeffler`), `bicomplexBesselJ` / `bicomplexCpow`
(`bicomplexFoxWright_zero_one_eq_besselJ`, plus the Remark 5 unsigned-series counterexample
`bicomplexBesselJ_unsigned_series_ne_witness` for `main.tex:469`), and Corollary 1 bicomplex
entireness (`bicomplexFoxWright_entire_of_upsilon_gt`).

## Source correspondence & errata
- `main.tex`: Section 3 (`\label{eq:d6}`, 450–475).
- `main.tex:469` omits $(-1)^k$ in ${}_0\Psi_1[-; (\mathcal{V}+1, 1); -Y^2/4]$; refuted at
  $\mathcal{V} = 0, Y = 2$ by `bicomplexBesselJ_unsigned_series_ne_witness`.
-/

public section

open Complex Real Filter Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2602_23764

/-! ### Remark 3: Bicomplex Generalized Hypergeometric Function ${}_mF_n$ -/

/-- The `k`-th series term of the bicomplex generalized hypergeometric function ${}_mF_n$. -/
noncomputable def bicomplexHypergeometricTerm {m n : ℕ} (μ : Fin m → Bicomplex)
    (ν : Fin n → Bicomplex) (Z : Bicomplex) (k : ℕ) : Bicomplex :=
  bicomplexDiv ((∏ i : Fin m, (ascPochhammer Bicomplex k).eval (μ i)) * Z ^ k)
    ((k.factorial : ℂ) • ∏ j : Fin n, (ascPochhammer Bicomplex k).eval (ν j))
/-- Unfolding formula for `bicomplexHypergeometricTerm`. -/
theorem bicomplexHypergeometricTerm_def {m n : ℕ} (μ : Fin m → Bicomplex)
    (ν : Fin n → Bicomplex) (Z : Bicomplex) (k : ℕ) :
    bicomplexHypergeometricTerm μ ν Z k =
      bicomplexDiv ((∏ i : Fin m, (ascPochhammer Bicomplex k).eval (μ i)) * Z ^ k)
        ((k.factorial : ℂ) • ∏ j : Fin n, (ascPochhammer Bicomplex k).eval (ν j)) := by rfl
/-- Idempotent projection of `bicomplexHypergeometricTerm`. -/
@[simp, grind =]
theorem bicomplexProj_hypergeometricTerm (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (ν : Fin n → Bicomplex) (Z : Bicomplex) (k : ℕ) :
    bicomplexProj p (bicomplexHypergeometricTerm μ ν Z k) =
      Hypergeometric.generalizedCoeff (fun i ↦ bicomplexProj p (μ i))
        (fun j ↦ bicomplexProj p (ν j)) (bicomplexProj p Z) k := by
  have heval (W : Bicomplex) : bicomplexProj p ((ascPochhammer Bicomplex k).eval W) =
      (ascPochhammer ℂ k).eval (bicomplexProj p W) := by
    change (bicomplexProj p).toRingHom ((ascPochhammer Bicomplex k).eval W) = _
    rw [← Polynomial.eval_map_apply, ascPochhammer_map]; rfl
  rw [bicomplexHypergeometricTerm_def, bicomplexProj_div, map_mul, map_prod, map_pow, map_smul,
    smul_eq_mul, map_prod, Hypergeometric.generalizedCoeff_def]
  simp only [heval]
/-- Bicomplex generalized hypergeometric function ${}_mF_n(\mu; \nu; Z)$ defined componentwise
on canonical orthogonal idempotents via `Hypergeometric.generalized`. -/
noncomputable def bicomplexHypergeometric {m n : ℕ} (μ : Fin m → Bicomplex)
    (ν : Fin n → Bicomplex) (Z : Bicomplex) : Bicomplex :=
  ofIdem
    (Hypergeometric.generalized (fun i ↦ bicomplexProj 0 (μ i))
      (fun j ↦ bicomplexProj 0 (ν j)) (bicomplexProj 0 Z))
    (Hypergeometric.generalized (fun i ↦ bicomplexProj 1 (μ i))
      (fun j ↦ bicomplexProj 1 (ν j)) (bicomplexProj 1 Z))
/-- Definitional unfolding of `bicomplexHypergeometric`. -/
theorem bicomplexHypergeometric_def {m n : ℕ} (μ : Fin m → Bicomplex)
    (ν : Fin n → Bicomplex) (Z : Bicomplex) :
    bicomplexHypergeometric μ ν Z =
      ofIdem
        (Hypergeometric.generalized (fun i ↦ bicomplexProj 0 (μ i))
          (fun j ↦ bicomplexProj 0 (ν j)) (bicomplexProj 0 Z))
        (Hypergeometric.generalized (fun i ↦ bicomplexProj 1 (μ i))
          (fun j ↦ bicomplexProj 1 (ν j)) (bicomplexProj 1 Z)) := by rfl
/-- Idempotent projection of `bicomplexHypergeometric`. -/
@[simp, grind =]
theorem bicomplexProj_hypergeometric (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (ν : Fin n → Bicomplex) (Z : Bicomplex) :
    bicomplexProj p (bicomplexHypergeometric μ ν Z) =
      Hypergeometric.generalized (fun i ↦ bicomplexProj p (μ i))
        (fun j ↦ bicomplexProj p (ν j)) (bicomplexProj p Z) := by
  fin_cases p <;> simp [bicomplexHypergeometric_def]
/-- Summability of `bicomplexHypergeometricTerm` yields `HasSum` to `bicomplexHypergeometric`. -/
theorem hasSum_bicomplexHypergeometric_of_summable {m n : ℕ} {μ : Fin m → Bicomplex}
    {ν : Fin n → Bicomplex} {Z : Bicomplex}
    (hsum : Summable (bicomplexHypergeometricTerm μ ν Z)) :
    HasSum (bicomplexHypergeometricTerm μ ν Z) (bicomplexHypergeometric μ ν Z) ∧
      bicomplexHypergeometric μ ν Z = ∑' k : ℕ, bicomplexHypergeometricTerm μ ν Z k := by
  have hcomp := summable_bicomplex_iff.mp hsum
  simp only [bicomplexProj_hypergeometricTerm] at hcomp
  have hh : HasSum (bicomplexHypergeometricTerm μ ν Z) (bicomplexHypergeometric μ ν Z) := by
    rw [hasSum_bicomplex_iff]
    simp only [bicomplexProj_hypergeometricTerm, bicomplexProj_hypergeometric,
      Hypergeometric.generalized_def]
    exact ⟨hcomp.1.hasSum, hcomp.2.hasSum⟩
  exact ⟨hh, hh.tsum_eq.symm⟩
private lemma gammaNonPoleSeq_one_of_gammaNonPole {W : Bicomplex} (hW : BicomplexGammaNonPole W)
    (p : Fin 2) : GammaNonPoleSeq (bicomplexProj p W) 1 := by
  rw [gammaNonPoleSeq_iff]; intro k r heq; rw [ofReal_one, mul_one] at heq
  exact hW.ne_neg_nat p (r + k) (by push_cast; linear_combination heq)
private lemma bicomplexFoxWrightTerm_one_eq_mul {m n : ℕ} {μ : Fin m → Bicomplex}
    {ν : Fin n → Bicomplex} (hμ : ∀ i, BicomplexGammaNonPole (μ i))
    (hν : ∀ j, BicomplexGammaNonPole (ν j)) (Z : Bicomplex) (k : ℕ) :
    bicomplexFoxWrightTerm μ (fun _ ↦ 1) ν (fun _ ↦ 1) Z k =
      bicomplexDiv (∏ i : Fin m, bicomplexGamma (μ i)) (∏ j : Fin n, bicomplexGamma (ν j)) *
        bicomplexHypergeometricTerm μ ν Z k := by
  have hp (p : Fin 2) : bicomplexProj p (bicomplexFoxWrightTerm μ (fun _ ↦ 1) ν (fun _ ↦ 1) Z k) =
      bicomplexProj p (bicomplexDiv (∏ i : Fin m, bicomplexGamma (μ i))
        (∏ j : Fin n, bicomplexGamma (ν j)) * bicomplexHypergeometricTerm μ ν Z k) := by
    simp only [bicomplexProj_foxWrightTerm, map_mul, bicomplexProj_div, map_prod,
      bicomplexProj_gamma, bicomplexProj_hypergeometricTerm, foxWrightTerm_def,
      Hypergeometric.generalizedCoeff_def, map_one, ofReal_one, mul_one]
    have hG (w : ℂ) (hw : ∀ m : ℕ, w ≠ -(m : ℂ)) :
        Complex.Gamma (w + (k : ℂ)) = Complex.Gamma w * (ascPochhammer ℂ k).eval w := by
      have h : Complex.Gamma (w + (k : ℂ)) / Complex.Gamma w = (ascPochhammer ℂ k).eval w :=
        Complex.Gamma_add_nat_div_Gamma_eq w hw
      rw [← h, mul_div_cancel₀ _ (Complex.Gamma_ne_zero hw)]
    have hA (i : Fin m) := hG (bicomplexProj p (μ i)) ((hμ i).ne_neg_nat p)
    have hB (j : Fin n) := hG (bicomplexProj p (ν j)) ((hν j).ne_neg_nat p)
    simp only [hA, hB, Finset.prod_mul_distrib]; ring
  exact bicomplex_ext (hp 0) (hp 1)
/-- **Remark 3 (`\label{eq:d6}`, `main.tex` lines 450–458)**: setting $M_i = N_j = 1$ reduces
${}_m\Psi_n$ to $\frac{\prod_i \Gamma_b(\mu_i)}{\prod_j \Gamma_b(\nu_j)} {}_mF_n(\mu; \nu; Z)$,
and Theorem 1 (`bicomplexFoxWright_case_i`, `case_viii`, `case_ix`) yields the matching
convergence classification for ${}_mF_n$ ($m \le n$, $m = n + 1$, and $n + 1 < m$). -/
theorem bicomplexFoxWright_eq_hypergeometric_of_one {m n : ℕ} {μ : Fin m → Bicomplex}
    {ν : Fin n → Bicomplex} (hμ : ∀ i, BicomplexGammaNonPole (μ i))
    (hν : ∀ j, BicomplexGammaNonPole (ν j)) (Z : Bicomplex) :
    bicomplexFoxWright μ (fun _ ↦ 1) ν (fun _ ↦ 1) Z =
      bicomplexDiv (∏ i : Fin m, bicomplexGamma (μ i)) (∏ j : Fin n, bicomplexGamma (ν j)) *
        bicomplexHypergeometric μ ν Z ∧
      (HyperbolicAbsConvergent (bicomplexFoxWrightTerm μ (fun _ ↦ 1) ν (fun _ ↦ 1) Z) ↔
        HyperbolicAbsConvergent (bicomplexHypergeometricTerm μ ν Z)) ∧
      (m ≤ n →
        HyperbolicAbsConvergent (bicomplexHypergeometricTerm μ ν Z) ∧
          HasSum (bicomplexHypergeometricTerm μ ν Z) (bicomplexHypergeometric μ ν Z)) ∧
      (m = n + 1 →
        (Z ∈ hyperbolicBall 0 1 →
          HyperbolicAbsConvergent (bicomplexHypergeometricTerm μ ν Z) ∧
            HasSum (bicomplexHypergeometricTerm μ ν Z) (bicomplexHypergeometric μ ν Z)) ∧
        (Z ∉ closure (hyperbolicBall 0 1) →
          ¬ Summable (bicomplexHypergeometricTerm μ ν Z))) ∧
      (n + 1 < m → Z ≠ 0 → ¬ Summable (bicomplexHypergeometricTerm μ ν Z)) := by
  let C : Bicomplex :=
    bicomplexDiv (∏ i : Fin m, bicomplexGamma (μ i)) (∏ j : Fin n, bicomplexGamma (ν j))
  have hC_proj (p : Fin 2) : bicomplexProj p C ≠ 0 := by
    simp only [C, bicomplexProj_div, map_prod, bicomplexProj_gamma]
    exact div_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero ((hμ i).ne_neg_nat p))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.Gamma_ne_zero ((hν j).ne_neg_nat p))
  have hC_unit : IsUnit C := (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 C).mpr hC_proj
  have heq : bicomplexFoxWright μ (fun _ ↦ 1) ν (fun _ ↦ 1) Z =
      C * bicomplexHypergeometric μ ν Z := by
    apply bicomplex_ext <;>
      · simp only [bicomplexProj_foxWright, map_mul, bicomplexProj_div, map_prod,
          bicomplexProj_gamma, bicomplexProj_hypergeometric, map_one, C]
        exact foxWright_eq_hypergeometric_of_one (fun i ↦ (hμ i).ne_neg_nat _)
          (fun j ↦ (hν j).ne_neg_nat _) _
  have habs_iff (W : Bicomplex) :
      HyperbolicAbsConvergent (bicomplexFoxWrightTerm μ (fun _ ↦ 1) ν (fun _ ↦ 1) W) ↔
        HyperbolicAbsConvergent (bicomplexHypergeometricTerm μ ν W) := by
    rw [(hyperbolicAbsConvergent_iff _).1, (hyperbolicAbsConvergent_iff _).1]
    simp_rw [bicomplexFoxWrightTerm_one_eq_mul hμ hν W, map_mul, norm_mul]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨(summable_mul_left_iff (norm_ne_zero_iff.mpr (hC_proj 0))).mp h0,
        (summable_mul_left_iff (norm_ne_zero_iff.mpr (hC_proj 1))).mp h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨h0.mul_left _, h1.mul_left _⟩⟩
  have hsum_iff (W : Bicomplex) :
      Summable (bicomplexFoxWrightTerm μ (fun _ ↦ 1) ν (fun _ ↦ 1) W) ↔
        Summable (bicomplexHypergeometricTerm μ ν W) := by
    have hseq : bicomplexFoxWrightTerm μ (fun _ ↦ 1) ν (fun _ ↦ 1) W =
        fun k ↦ C * bicomplexHypergeometricTerm μ ν W k :=
      funext (bicomplexFoxWrightTerm_one_eq_mul hμ hν W)
    have hmul (c : Bicomplex) {f : ℕ → Bicomplex} (hf : Summable f) :
        Summable (fun k ↦ c * f k) := by
      rw [summable_bicomplex_iff] at hf ⊢; simp only [map_mul]
      exact ⟨hf.1.mul_left _, hf.2.mul_left _⟩
    obtain ⟨u, hu⟩ := hC_unit
    rw [hseq]
    exact ⟨fun hs ↦ (hmul (↑u⁻¹) hs).congr fun k ↦ by
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul], hmul C⟩
  have hM1 : ∀ _ : Fin m, IsPosHyperbolic (1 : Hyperbolic) := fun _ ↦ by simp
  have hN1 : ∀ _ : Fin n, IsPosHyperbolic (1 : Hyperbolic) := fun _ ↦ by simp
  have hnum1 : BicomplexFoxWrightNumerNonPole μ (fun _ ↦ 1) :=
    (bicomplexFoxWrightNumerNonPole_iff _ _).mpr fun p ↦ (foxWrightNumerNonPole_iff _ _).mpr
      fun i ↦ by rw [map_one]; exact gammaNonPoleSeq_one_of_gammaNonPole (hμ i) p
  have hden1 : BicomplexFoxWrightDenomNonPole ν (fun _ ↦ 1) :=
    (bicomplexFoxWrightDenomNonPole_iff _ _).mpr fun p ↦ (foxWrightDenomNonPole_iff _ _).mpr
      fun j ↦ by rw [map_one]; exact gammaNonPoleSeq_one_of_gammaNonPole (hν j) p
  have hUps_proj (p : Fin 2) :
      hyperbolicProj p (bicomplexUpsilon (fun _ : Fin m ↦ (1 : Hyperbolic)) (fun _ : Fin n ↦ 1)) =
        (n : ℝ) - (m : ℝ) := by simp [bicomplexUpsilon_def]
  have hRad1 : bicomplexCriticalRadius (fun _ : Fin m ↦ (1 : Hyperbolic)) (fun _ : Fin n ↦ 1) =
      1 := by
    apply hyperbolic_ext <;> simp [bicomplexCriticalRadius_def, hyperbolicRpow_def]
  have hfromAbs (habs : HyperbolicAbsConvergent (bicomplexHypergeometricTerm μ ν Z)) :
      HyperbolicAbsConvergent (bicomplexHypergeometricTerm μ ν Z) ∧
        HasSum (bicomplexHypergeometricTerm μ ν Z) (bicomplexHypergeometric μ ν Z) :=
    ⟨habs, (hasSum_bicomplexHypergeometric_of_summable
      ((hyperbolicAbsConvergent_iff _).2.2 habs)).1⟩
  refine ⟨heq, habs_iff Z, fun hmn ↦ ?_, fun hmn ↦ ?_, fun hmn hZ ↦ ?_⟩
  · have hΥ : (-1 : Hyperbolic) <_h
        bicomplexUpsilon (fun _ : Fin m ↦ (1 : Hyperbolic)) (fun _ : Fin n ↦ 1) := by
      rw [hyperbolicStrictLt_iff]; simp only [map_neg, map_one, hUps_proj]
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; exact ⟨by linarith, by linarith⟩
    exact hfromAbs ((habs_iff Z).mp (bicomplexFoxWright_case_i hM1 hN1 hnum1 hden1 hΥ Z).1)
  · have hΥ : bicomplexUpsilon (fun _ : Fin m ↦ (1 : Hyperbolic)) (fun _ : Fin n ↦ 1) = -1 := by
      apply hyperbolic_ext <;> simp [hUps_proj, hmn]
    have hc := bicomplexFoxWright_case_viii hM1 hN1 hnum1 hden1 hΥ
    rw [hRad1] at hc
    exact ⟨fun hZ ↦ hfromAbs ((habs_iff Z).mp (hc.1 Z hZ).1),
      fun hZ hsum ↦ hc.2 Z hZ ((hsum_iff Z).mpr hsum)⟩
  · have hΥ : bicomplexUpsilon (fun _ : Fin m ↦ (1 : Hyperbolic)) (fun _ : Fin n ↦ 1) <_h
        (-1 : Hyperbolic) := by
      rw [hyperbolicStrictLt_iff]; simp only [map_neg, map_one, hUps_proj]
      have : (n : ℝ) + 1 < (m : ℝ) := by exact_mod_cast hmn
      exact ⟨by linarith, by linarith⟩
    exact fun hsum ↦ (bicomplexFoxWright_case_ix hM1 hN1 hnum1 hden1 hΥ).1 Z hZ
      ((hsum_iff Z).mpr hsum)

/-! ### Remark 4: Bicomplex Two-Parameter Mittag–Leffler Function $E_{N_1, \nu_1}$ -/

/-- Bicomplex two-parameter Mittag–Leffler function $E_{A, B}(Z)$ defined componentwise on
canonical orthogonal idempotents via `Complex.mittagLeffler`. -/
noncomputable def bicomplexMittagLeffler (A B Z : Bicomplex) : Bicomplex :=
  ofIdem (Complex.mittagLeffler (bicomplexProj 0 A) (bicomplexProj 0 B) (bicomplexProj 0 Z))
    (Complex.mittagLeffler (bicomplexProj 1 A) (bicomplexProj 1 B) (bicomplexProj 1 Z))
/-- Definitional unfolding of `bicomplexMittagLeffler`. -/
theorem bicomplexMittagLeffler_def (A B Z : Bicomplex) :
    bicomplexMittagLeffler A B Z =
      ofIdem (Complex.mittagLeffler (bicomplexProj 0 A) (bicomplexProj 0 B) (bicomplexProj 0 Z))
        (Complex.mittagLeffler (bicomplexProj 1 A) (bicomplexProj 1 B) (bicomplexProj 1 Z)) := by
  rfl
/-- Idempotent projection of `bicomplexMittagLeffler`. -/
@[simp, grind =]
theorem bicomplexProj_mittagLeffler (p : Fin 2) (A B Z : Bicomplex) :
    bicomplexProj p (bicomplexMittagLeffler A B Z) =
      Complex.mittagLeffler (bicomplexProj p A) (bicomplexProj p B) (bicomplexProj p Z) := by
  fin_cases p <;> simp [bicomplexMittagLeffler_def]
/-- **Remark 4 (`\label{eq:b9}`, `main.tex` lines 459–465)**: setting $m = n = \mu_1 = M_1 = 1$
reduces ${}_1\Psi_1[(1, 1); (\nu_1, N_1); Z]$ to $E_{N_1, \nu_1}(Z)$. -/
theorem bicomplexFoxWright_one_one_eq_mittagLeffler (ν : Fin 1 → Bicomplex)
    (N : Fin 1 → Hyperbolic) (Z : Bicomplex) :
    bicomplexFoxWright (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ν N Z =
      bicomplexMittagLeffler ((N 0 : Hyperbolic) : Bicomplex) (ν 0) Z := by
  apply bicomplex_ext <;>
    · simp only [bicomplexProj_foxWright, map_one, bicomplexProj_mittagLeffler,
        ← Multicomplex.projPerplex_real_coe]
      exact foxWright_one_one_eq_mittagLeffler _ _ _

/-! ### Remark 5: Bicomplex Bessel Function $J_V(Y)$ and Unsigned-Series Counterexample -/

/-- Bicomplex Bessel function of the first kind $J_V(Y)$ defined componentwise on canonical
orthogonal idempotents via `Complex.besselJ`. -/
noncomputable def bicomplexBesselJ (V Y : Bicomplex) : Bicomplex :=
  ofIdem (Complex.besselJ (bicomplexProj 0 V) (bicomplexProj 0 Y))
    (Complex.besselJ (bicomplexProj 1 V) (bicomplexProj 1 Y))
/-- Definitional unfolding of `bicomplexBesselJ`. -/
theorem bicomplexBesselJ_def (V Y : Bicomplex) :
    bicomplexBesselJ V Y =
      ofIdem (Complex.besselJ (bicomplexProj 0 V) (bicomplexProj 0 Y))
        (Complex.besselJ (bicomplexProj 1 V) (bicomplexProj 1 Y)) := by rfl
/-- Idempotent projection of `bicomplexBesselJ`. -/
@[simp, grind =]
theorem bicomplexProj_besselJ (p : Fin 2) (V Y : Bicomplex) :
    bicomplexProj p (bicomplexBesselJ V Y) =
      Complex.besselJ (bicomplexProj p V) (bicomplexProj p Y) := by
  fin_cases p <;> simp [bicomplexBesselJ_def]
/-- Bicomplex complex power $Z^W$ defined componentwise on canonical orthogonal idempotents. -/
noncomputable def bicomplexCpow (Z W : Bicomplex) : Bicomplex :=
  ofIdem ((bicomplexProj 0 Z) ^ (bicomplexProj 0 W)) ((bicomplexProj 1 Z) ^ (bicomplexProj 1 W))
/-- Definitional unfolding of `bicomplexCpow`. -/
theorem bicomplexCpow_def (Z W : Bicomplex) :
    bicomplexCpow Z W =
      ofIdem ((bicomplexProj 0 Z) ^ (bicomplexProj 0 W))
        ((bicomplexProj 1 Z) ^ (bicomplexProj 1 W)) := by rfl
/-- Idempotent projection of `bicomplexCpow`. -/
@[simp, grind =]
theorem bicomplexProj_cpow (p : Fin 2) (Z W : Bicomplex) :
    bicomplexProj p (bicomplexCpow Z W) = (bicomplexProj p Z) ^ (bicomplexProj p W) := by
  fin_cases p <;> simp [bicomplexCpow_def]
/-- **Remark 5 (`main.tex` lines 466–472, repaired alternating sign)**: for any $V \in \mathbb{BC}$
and invertible $Y \in \mathbb{BC}$, ${}_0\Psi_1[-; (\mathcal{V}+1, 1); -Y^2/4]$ equals the signed
series $\sum_{k=0}^\infty \frac{(-1)^k Y^{2k}}{4^k k!\, \Gamma_b(\mathcal{V}+1+k)}$ and equals
$(Y/2)^{-\mathcal{V}} J_{\mathcal{V}}(Y)$. -/
theorem bicomplexFoxWright_zero_one_eq_besselJ {V Y : Bicomplex} (hY : IsUnit Y) :
    bicomplexFoxWright Fin.elim0 Fin.elim0 ![V + 1] ![(1 : Hyperbolic)]
        (-bicomplexDiv (Y ^ 2) ((4 : ℂ) • 1)) =
      (∑' k : ℕ, (-1 : ℂ) ^ k • bicomplexDiv (Y ^ (2 * k))
        (((4 : ℂ) ^ k * (k.factorial : ℂ)) •
          bicomplexGamma (V + ((k + 1 : ℕ) : ℂ) • 1))) ∧
      (∑' k : ℕ, (-1 : ℂ) ^ k • bicomplexDiv (Y ^ (2 * k))
        (((4 : ℂ) ^ k * (k.factorial : ℂ)) •
          bicomplexGamma (V + ((k + 1 : ℕ) : ℂ) • 1))) =
        bicomplexCpow (bicomplexDiv Y ((2 : ℂ) • 1)) (-V) * bicomplexBesselJ V Y := by
  let S : ℕ → Bicomplex := fun k ↦ (-1 : ℂ) ^ k • bicomplexDiv (Y ^ (2 * k))
    (((4 : ℂ) ^ k * (k.factorial : ℂ)) • bicomplexGamma (V + ((k + 1 : ℕ) : ℂ) • 1))
  have hY_proj := (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 Y).mp hY
  have hterm_eq (k : ℕ) :
      bicomplexFoxWrightTerm Fin.elim0 Fin.elim0 ![V + 1] ![(1 : Hyperbolic)]
        (-bicomplexDiv (Y ^ 2) ((4 : ℂ) • 1)) k = S k := by
    have hp (p : Fin 2) :
        bicomplexProj p (bicomplexFoxWrightTerm Fin.elim0 Fin.elim0 ![V + 1] ![(1 : Hyperbolic)]
          (-bicomplexDiv (Y ^ 2) ((4 : ℂ) • 1)) k) = bicomplexProj p (S k) := by
      simp only [S, bicomplexProj_foxWrightTerm, map_neg, bicomplexProj_div, map_pow, map_smul,
        map_one, smul_eq_mul, mul_one, ofReal_one, Fin.prod_univ_zero, Fin.prod_univ_one,
        Matrix.cons_val_zero, map_add, bicomplexProj_gamma, foxWrightTerm_def]
      have h1 : (-((bicomplexProj p Y) ^ 2 / 4)) ^ k =
          (-1 : ℂ) ^ k * (bicomplexProj p Y) ^ (2 * k) / (4 : ℂ) ^ k := by
        rw [neg_eq_neg_one_mul, mul_pow, div_pow, ← pow_mul]; ring
      have h2 : bicomplexProj p V + 1 + (k : ℂ) = bicomplexProj p V + ((k + 1 : ℕ) : ℂ) := by
        push_cast; ring
      rw [h1, h2]; ring
    exact bicomplex_ext (hp 0) (hp 1)
  have hcomp_hasSum (p : Fin 2) : HasSum (fun k ↦ bicomplexProj p (S k))
      (((bicomplexProj p Y / 2) ^ (-bicomplexProj p V)) *
        Complex.besselJ (bicomplexProj p V) (bicomplexProj p Y)) := by
    have hy2 : bicomplexProj p Y / 2 ≠ 0 := div_ne_zero (hY_proj p) two_ne_zero
    refine ((Complex.hasSum_besselJ (bicomplexProj p V) (bicomplexProj p Y)).mul_left
      ((bicomplexProj p Y / 2) ^ (-bicomplexProj p V))).congr_fun fun k ↦ ?_
    have hpow : (bicomplexProj p Y / 2) ^ (-bicomplexProj p V) *
        (bicomplexProj p Y / 2) ^ (2 * (k : ℂ) + bicomplexProj p V) =
        (bicomplexProj p Y) ^ (2 * k) / (4 : ℂ) ^ k := by
      rw [← Complex.cpow_add _ _ hy2, show -bicomplexProj p V + (2 * (k : ℂ) + bicomplexProj p V)
          = ((2 * k : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast, div_pow,
        pow_mul (2 : ℂ) 2 k, show (2 : ℂ) ^ 2 = 4 by norm_num]
    simp only [S, map_smul, bicomplexProj_div, map_pow, smul_eq_mul, map_one, mul_one,
      bicomplexProj_gamma, map_add]
    have hg : (k : ℂ) + bicomplexProj p V + 1 = bicomplexProj p V + ((k + 1 : ℕ) : ℂ) := by
      push_cast; ring
    have hrhs : (bicomplexProj p Y / 2) ^ (-bicomplexProj p V) *
        ((-1 : ℂ) ^ k * (bicomplexProj p Y / 2) ^ (2 * (k : ℂ) + bicomplexProj p V) /
          ((k.factorial : ℂ) * Complex.Gamma (bicomplexProj p V + ((k + 1 : ℕ) : ℂ)))) =
        (-1 : ℂ) ^ k * ((bicomplexProj p Y) ^ (2 * k) /
          ((4 : ℂ) ^ k * (k.factorial : ℂ) *
            Complex.Gamma (bicomplexProj p V + ((k + 1 : ℕ) : ℂ)))) := by
      rw [mul_div_assoc', mul_left_comm ((bicomplexProj p Y / 2) ^ (-bicomplexProj p V)), hpow]
      ring
    rw [hg, hrhs]
  have hHasSum : HasSum S (bicomplexCpow (bicomplexDiv Y ((2 : ℂ) • 1)) (-V) *
      bicomplexBesselJ V Y) := by
    rw [hasSum_bicomplex_iff]
    simp only [map_mul, bicomplexProj_cpow, bicomplexProj_div, map_smul, map_one, smul_eq_mul,
      mul_one, map_neg, bicomplexProj_besselJ]
    exact ⟨hcomp_hasSum 0, hcomp_hasSum 1⟩
  have hfw_eq := (hasSum_bicomplexFoxWrightTerm_of_summable
    (hHasSum.summable.congr fun k ↦ (hterm_eq k).symm)).2
  simp_rw [hterm_eq] at hfw_eq; exact ⟨hfw_eq, hHasSum.tsum_eq⟩
/-- **Counterexample to Printed Unsigned Remark 5 Series (`main.tex` line 469)**: at
$\mathcal{V} = 0, Y = 2$ (a unit in $\mathbb{BC}$), the printed unsigned series has
$e_1$-component $\sum_{k=0}^\infty \frac{1}{(k!)^2} \ge 2 > 1 \ge J_0(2)$, refuting the
missing $(-1)^k$ factor. -/
theorem bicomplexBesselJ_unsigned_series_ne_witness :
    let Y : Bicomplex := (2 : ℂ) • 1
    IsUnit Y ∧
      (∑' k : ℕ, bicomplexDiv (Y ^ (2 * k))
        (((4 : ℂ) ^ k * (k.factorial : ℂ)) •
          bicomplexGamma ((0 : Bicomplex) + ((k + 1 : ℕ) : ℂ) • 1))) ≠
        bicomplexCpow (bicomplexDiv Y ((2 : ℂ) • 1)) 0 * bicomplexBesselJ 0 Y := by
  let Y : Bicomplex := (2 : ℂ) • 1
  have hY : IsUnit Y := (Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1 Y).mpr fun p ↦ by
    change bicomplexProj p ((2 : ℂ) • 1) ≠ 0; simp
  refine ⟨hY, ?_⟩
  let u : ℕ → Bicomplex := fun k ↦ bicomplexDiv (Y ^ (2 * k))
    (((4 : ℂ) ^ k * (k.factorial : ℂ)) • bicomplexGamma ((0 : Bicomplex) + ((k + 1 : ℕ) : ℂ) • 1))
  let s : ℕ → ℝ := fun k ↦ 1 / (k.factorial : ℝ) ^ 2
  have hs_sum : Summable s := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial 1)
    have hk1 : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr k.factorial_pos
    simp only [one_pow, one_div, s]; exact inv_anti₀ (by positivity) (by nlinarith)
  have hu_proj (p : Fin 2) (k : ℕ) : bicomplexProj p (u k) = (s k : ℂ) := by
    simp only [u, Y, bicomplexProj_div, map_pow, map_smul, map_one, smul_eq_mul, mul_one,
      zero_add, bicomplexProj_gamma, s]
    have h2 : (2 : ℂ) ^ (2 * k) = (4 : ℂ) ^ k := by rw [pow_mul]; norm_num
    have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [h2, show ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 by push_cast; ring, Complex.Gamma_nat_eq_factorial]
    push_cast; field_simp [h4, hf]
  have hu_sum : Summable u := summable_bicomplex_iff.mpr
    ⟨(Complex.summable_ofReal.mpr hs_sum).congr fun k ↦ (hu_proj 0 k).symm,
     (Complex.summable_ofReal.mpr hs_sum).congr fun k ↦ (hu_proj 1 k).symm⟩
  have hproj_lhs : bicomplexProj 0 (∑' k : ℕ, u k) = ((∑' k : ℕ, s k : ℝ) : ℂ) := by
    rw [← bicomplexProjCLM_apply 0, ← ((bicomplexProjCLM 0).hasSum hu_sum.hasSum).tsum_eq,
      Complex.ofReal_tsum]
    congr 1; ext k; rw [bicomplexProjCLM_apply, hu_proj 0 k]
  have hproj_rhs : bicomplexProj 0
      (bicomplexCpow (bicomplexDiv Y ((2 : ℂ) • 1)) 0 * bicomplexBesselJ 0 Y) =
      (Real.besselJ 0 2 : ℂ) := by
    simp only [Y, map_mul, bicomplexProj_cpow, bicomplexProj_div, map_smul, map_one, smul_eq_mul,
      mul_one, map_zero, div_self (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_zero, one_mul,
      bicomplexProj_besselJ]
    simpa using (Real.ofReal_besselJ_intCast (0 : ℤ) 2).symm
  have hge2 : (2 : ℝ) ≤ ∑' k : ℕ, s k := by
    have hpart : (∑ k ∈ Finset.range 2, s k) = 2 := by simp [Finset.sum_range_succ, s]; norm_num
    linarith [hs_sum.sum_le_tsum (Finset.range 2) fun k _ ↦ by dsimp [s]; positivity]
  have hle1 : Real.besselJ 0 2 ≤ 1 := by simpa using (abs_le.mp (Real.abs_besselJ_int_le_one 0 2)).2
  intro heq; have h0 := congrArg (fun Z ↦ (bicomplexProj 0 Z).re) heq
  rw [hproj_lhs, hproj_rhs, Complex.ofReal_re, Complex.ofReal_re] at h0; linarith

/-! ### Corollary 1: Entireness on $\mathbb{BC}$ When $\Upsilon >_h -1$ -/

/-- **Corollary 1 (`main.tex` lines 473–475)**: when $M_i, N_j \in \mathbb{D}^+ \setminus
\mathbb{O}_2$, non-pole conditions hold, and $\Upsilon >_h -1$, both idempotent component
functions are entire on $\mathbb{C}$ and ${}_m\Psi_n$ is `ℂ`-differentiable on $\mathbb{BC}$. -/
theorem bicomplexFoxWright_entire_of_upsilon_gt {m n : ℕ} {μ : Fin m → Bicomplex}
    {M : Fin m → Hyperbolic} {ν : Fin n → Bicomplex} {N : Fin n → Hyperbolic}
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j))
    (hnum : BicomplexFoxWrightNumerNonPole μ M) (hden : BicomplexFoxWrightDenomNonPole ν N)
    (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N) :
    (∀ p : Fin 2, Differentiable ℂ (fun z : ℂ ↦
      foxWright (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j)) z)) ∧
      Differentiable ℂ (bicomplexFoxWright μ M ν N) := by
  let fw : Fin 2 → ℂ → ℂ := fun p z ↦
    foxWright (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
      (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j)) z
  have hdiff_comp : ∀ p : Fin 2, Differentiable ℂ (fw p) := fun p ↦ by
    have hΔ : 0 < foxWrightDelta (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ hyperbolicProj p (N j)) := by
      rw [foxWrightDelta_pos_iff, ← hyperbolicProj_bicomplexUpsilon]
      have h := (hyperbolicStrictLt_iff _ _).mp hΥ
      fin_cases p <;> [simpa using h.1; simpa using h.2]
    exact differentiable_foxWright_of_delta_pos (fun i ↦ (hM i).proj p)
      (fun j ↦ (hN j).proj p) ((bicomplexFoxWrightNumerNonPole_iff _ _).mp hnum p)
      ((bicomplexFoxWrightDenomNonPole_iff _ _).mp hden p) hΔ
  refine ⟨hdiff_comp, ?_⟩
  have hrew : bicomplexFoxWright μ M ν N = fun Z : Bicomplex ↦
      ofIdemCLM (fw 0 (bicomplexProjCLM 0 Z), fw 1 (bicomplexProjCLM 1 Z)) :=
    funext fun Z ↦ by simp [fw, bicomplexFoxWright_def]
  rw [hrew]
  exact ofIdemCLM.differentiable.comp
    (((hdiff_comp 0).comp (bicomplexProjCLM 0).differentiable).prodMk
      ((hdiff_comp 1).comp (bicomplexProjCLM 1).differentiable))

end Papers.arxiv_2602_23764
