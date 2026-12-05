module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastien Andre-Sloan, Dibyakanti Kumar,
   Alejandro F Frangi, Anirbit Mukherjee, "Generalization Bounds for Physics-Informed Neural
   Networks for the Incompressible Navier-Stokes Equations", arXiv:2603.23072 (v1),
   https://arxiv.org/abs/2603.23072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23072.Activations

import Papers.arxiv_2603_23072.Contraction
import Papers.arxiv_2603_23072.Operators

/-!
# Rademacher Generalization Bounds and Sample Complexity for Navier–Stokes PINNs

Formalizes the main Rademacher-based generalization bounds, concrete activation specializations,
and sample-complexity corollaries of Sections 3 and 4 of Andre-Sloan, Kumar, Frangi, and Mukherjee
(`arXiv:2603.23072v1`) under standard Lean axioms.

## Main declarations

- `nsRadConst1`, `nsRadConst2`: Rademacher constants $C_1$ and $C_2$.
- `empiricalRademacherComplexity_residualLoss_coordWeightClass_le`,
  `residualRademacherComplexity_coordWeightClass_le`,
  `empiricalRademacherComplexity_initialLoss_pinnNet_le`,
  `initialRademacherComplexity_pinnNet_le`: empirical and population Rademacher bounds.
- `pinn_generalization_bound_repaired_sharp`, `pinn_generalization_bound_repaired`,
  `pinn_generalization_bound_dim_one`, `pinn_generalization_bound_tanh`,
  `pinn_generalization_bound_tanhCube`: $(d+1)$-dimensional repaired, $d = 1$ verbatim, and
  $\tanh$ / $\tanh^3$ Huber-loss generalization bounds.
- `minInteriorSamples`, `minInitialSamples`, `pinn_sample_complexity_repaired`,
  `pinn_sample_complexity_dim_one`, `pinnExpectedGeneralizationError_minSamples_le`,
  `isBigO_minInteriorSamples`, `isBigO_minInitialSamples`, `minSampleRatio_le`,
  `isBigO_minSampleRatio`: sample complexity and collocation sample ratio bounds.

## Source correspondence

- `Sections/MainResults.tex` `\label{thm:NSRad}`, Remark 1, `\label{lem:NSRad}`, Remark 2.
- `Sections/NSMainProof.tex` `\label{eq:Rres}`, `\label{eq:radboundini:1}`. -/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2603_23072

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory RealInnerProductSpace Topology

/-! ### 1. Rademacher Constants $C_1$ and $C_2$ -/

/-- Gradient-scale Rademacher constant $C_1$. -/
def nsRadConst1 (ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Lσ Lσ' Lσ'' Bσ Bσ' : ℝ) : ℝ :=
  2 * Bf1 * Lσ' + 4 * Bf2 * (Bσ * Lσ' + Bσ' * Lσ) + 2 * Bf3 * Lσ' +
    2 * ν * Bf4 * Lσ'' + 2 * lam0 * Bf5 * Lσ'
lemma nsRadConst1_def (ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Lσ Lσ' Lσ'' Bσ Bσ' : ℝ) :
    nsRadConst1 ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Lσ Lσ' Lσ'' Bσ Bσ' = 2 * Bf1 * Lσ' + 4 * Bf2 *
      (Bσ * Lσ' + Bσ' * Lσ) + 2 * Bf3 * Lσ' + 2 * ν * Bf4 * Lσ'' + 2 * lam0 * Bf5 * Lσ' := rfl
/-- Origin-offset Rademacher constant $C_2$. -/
def nsRadConst2 (ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Bσ' c0 c1 c2 : ℝ) : ℝ :=
  Bf1 * |c1| + Bf2 * (2 * Bσ' * |c0| + |c0 * c1|) + Bf3 * |c1| + ν * Bf4 * |c2| + lam0 * Bf5 * |c1|
lemma nsRadConst2_def (ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Bσ' c0 c1 c2 : ℝ) :
    nsRadConst2 ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Bσ' c0 c1 c2 = Bf1 * |c1| +
      Bf2 * (2 * Bσ' * |c0| + |c0 * c1|) + Bf3 * |c1| + ν * Bf4 * |c2| + lam0 * Bf5 * |c1| := rfl
/-- Nonnegativity of `nsRadConst1` under nonnegative physical, weight, and regularity bounds. -/
theorem nsRadConst1_nonneg {ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Lσ Lσ' Lσ'' Bσ Bσ' : ℝ}
    (hν : 0 ≤ ν) (hlam0 : 0 ≤ lam0) (hBf1 : 0 ≤ Bf1) (hBf2 : 0 ≤ Bf2) (hBf3 : 0 ≤ Bf3)
    (hBf4 : 0 ≤ Bf4) (hBf5 : 0 ≤ Bf5) (hLσ : 0 ≤ Lσ) (hLσ' : 0 ≤ Lσ') (hLσ'' : 0 ≤ Lσ'')
    (hBσ : 0 ≤ Bσ) (hBσ' : 0 ≤ Bσ') :
    0 ≤ nsRadConst1 ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Lσ Lσ' Lσ'' Bσ Bσ' := by
  rw [nsRadConst1_def]; positivity
/-- Nonnegativity of `nsRadConst2` under nonnegative physical, weight, and $B_{\sigma'}$ bounds. -/
theorem nsRadConst2_nonneg {ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Bσ' : ℝ}
    (hν : 0 ≤ ν) (hlam0 : 0 ≤ lam0) (hBf1 : 0 ≤ Bf1) (hBf2 : 0 ≤ Bf2) (hBf3 : 0 ≤ Bf3)
    (hBf4 : 0 ≤ Bf4) (hBf5 : 0 ≤ Bf5) (hBσ' : 0 ≤ Bσ') (c0 c1 c2 : ℝ) :
    0 ≤ nsRadConst2 ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Bσ' c0 c1 c2 := by rw [nsRadConst2_def]; positivity
/-- When the activation and its first two derivatives vanish at $0$, `nsRadConst2` is $0$. -/
theorem nsRadConst2_zero_origin (ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Bσ' : ℝ) :
    nsRadConst2 ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Bσ' 0 0 0 = 0 := by simp [nsRadConst2_def]

/-! ### 2. Internal Empirical Rademacher Decomposition Helpers -/

private abbrev WeightMat (p d : ℕ) := Matrix (Fin p) (Fin (d + 1)) ℝ
local notation "WMat" => Matrix (Fin _) (Fin (_ + 1)) ℝ

private lemma lipschitz_nonneg {φ : ℝ → ℝ} {L : ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ L * |x - y|) :
    0 ≤ L := by simpa using (abs_nonneg (φ 1 - φ 0)).trans (hφ 1 0)
private lemma continuous_of_lipschitz {φ : ℝ → ℝ} {L : ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ L * |x - y|) :
    Continuous φ := (lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal L (lipschitz_nonneg hφ)] using hφ x y :
        LipschitzWith L.toNNReal φ).continuous
private lemma row_bound_nonneg {p d : ℕ} (hp : 0 < p) {𝒞 : Set (WeightMat p d)} (h0 : 0 ∈ 𝒞)
    {Bw : ℝ} (hBw : ∀ W ∈ 𝒞, ∀ q, ‖rowVec W q‖ ≤ Bw) : 0 ≤ Bw :=
  (norm_nonneg _).trans (hBw 0 h0 ⟨0, hp⟩)
private lemma div_mul_sqrt_cancel {a b : ℝ} {n : ℕ} (hn : 0 < (n : ℝ)) :
    (a / (n : ℝ)) * (b * √(n : ℝ)) = a * b / √(n : ℝ) := by
  have hs_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'; have hn_ne : (n : ℝ) ≠ 0 := hn.ne'
  rw [eq_div_iff hs_ne, show (a / (n : ℝ)) * (b * √(n : ℝ)) * √(n : ℝ) =
    (a / (n : ℝ)) * b * (√(n : ℝ) * √(n : ℝ)) by ring, Real.mul_self_sqrt hn.le]; field_simp
private def radTerm {ι : Type*} {n : ℕ} (𝒞 : Set ι) (g : ι → Fin n → ℝ) : ℝ :=
  empiricalRademacherComplexity (g '' 𝒞) id
private lemma radTerm_eq_expect {ι : Type*} {n : ℕ} (𝒞 : Set ι) (g : ι → Fin n → ℝ) :
    radTerm 𝒞 g = 𝔼 ε : Fin n → ℤˣ,
      sSup ((fun W ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g W i) '' 𝒞) := by
  have huniv : @Finset.univ (Fin n → ℤˣ) (@Pi.instFintype _ _ (Classical.decEq _) _ _) =
      Finset.univ := by ext; simp
  rw [radTerm, empiricalRademacherComplexity_def, huniv, Fintype.card_fin]
  exact Finset.expect_congr rfl fun _ _ ↦ by rw [← Set.image_comp]; rfl
private lemma empRad_image_eq_radTerm {ι α β : Type*} {n : ℕ}
    (𝒞 : Set ι) (P : ι → β) (L : β → α → ℝ) (S : Fin n → α) :
    empiricalRademacherComplexity ((fun h ↦ L h) '' (P '' 𝒞)) S =
      radTerm 𝒞 (fun W i ↦ L (P W) (S i)) := by
  rw [radTerm, empiricalRademacherComplexity_eq_rademacherComplexity,
    empiricalRademacherComplexity_eq_rademacherComplexity]; simp only [Set.image_image, id_eq]
private def bddOn {ι : Type*} {n : ℕ} (𝒞 : Set ι) (g : ι → Fin n → ℝ) : Prop :=
  ∃ C, ∀ f ∈ g '' 𝒞, ∀ i : Fin n, |f i| ≤ C
private lemma radTerm_sum_le {ι κ : Type*} [Fintype κ] {n : ℕ} {𝒞 : Set ι} (h𝒞 : 𝒞.Nonempty)
    {g : κ → ι → Fin n → ℝ} (hb : ∀ k : κ, bddOn 𝒞 (g k)) :
    radTerm 𝒞 (fun W i ↦ ∑ k : κ, g k W i) ≤ ∑ k : κ, radTerm 𝒞 (g k) := by
  choose C hC using hb; simp_rw [radTerm_eq_expect]; rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun ε _ ↦ csSup_le (h𝒞.image _) ?_; rintro _ ⟨W, hW, rfl⟩
  dsimp only; rw [show (n : ℝ)⁻¹ * (∑ i : Fin n, ((ε i : ℤ) : ℝ) * ∑ k : κ, g k W i) =
      ∑ k : κ, (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g k W i by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]]
  refine Finset.sum_le_sum fun k _ ↦ le_csSup ⟨(n : ℝ)⁻¹ * ∑ _ : Fin n, max (C k) 0, ?_⟩
    (mem_image_of_mem _ hW); rintro _ ⟨W', hW', rfl⟩
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hz : |((ε i : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  rw [abs_mul, hz, one_mul]; exact (hC k _ (mem_image_of_mem _ hW') i).trans (le_max_left _ _)
private lemma radTerm_add_le {ι : Type*} {n : ℕ} {𝒞 : Set ι} (h𝒞 : 𝒞.Nonempty)
    {g₁ g₂ : ι → Fin n → ℝ} (hb₁ : bddOn 𝒞 g₁) (hb₂ : bddOn 𝒞 g₂) :
    radTerm 𝒞 (fun W i ↦ g₁ W i + g₂ W i) ≤ radTerm 𝒞 g₁ + radTerm 𝒞 g₂ := by
  simpa [Fin.sum_univ_two] using
    radTerm_sum_le h𝒞 (g := ![g₁, g₂]) (Fin.forall_fin_two.mpr ⟨hb₁, hb₂⟩)
private lemma radTerm_const_mul {ι : Type*} {n : ℕ} (𝒞 : Set ι) {c : ℝ} (hc : 0 ≤ c)
    (g : ι → Fin n → ℝ) : radTerm 𝒞 (fun W i ↦ c * g W i) = c * radTerm 𝒞 g := by
  rw [radTerm, show (fun W i ↦ c * g W i) '' 𝒞 = (c • ·) '' (g '' 𝒞) by
    ext; simp [Set.mem_image, Pi.smul_def], empiricalRademacherComplexity_smul_of_nonneg hc]; rfl
private lemma radTerm_neg_const_mul {ι : Type*} {n : ℕ} (𝒞 : Set ι) {c : ℝ} (hc : 0 ≤ c)
    (g : ι → Fin n → ℝ) : radTerm 𝒞 (fun W i ↦ -c * g W i) = c * radTerm 𝒞 g := by
  rw [radTerm, show (fun W i ↦ -c * g W i) '' 𝒞 = (-·) '' ((fun W i ↦ c * g W i) '' 𝒞) by
    ext; simp [Set.mem_image, Pi.neg_def, neg_mul], empiricalRademacherComplexity_neg,
    ← radTerm, radTerm_const_mul 𝒞 hc]
private lemma radTerm_sub_free {ι : Type*} {n : ℕ} {𝒞 : Set ι} {g : ι → Fin n → ℝ}
    (hb : bddOn 𝒞 g) (v : Fin n → ℝ) : radTerm 𝒞 (fun W i ↦ g W i - v i) = radTerm 𝒞 g := by
  rw [radTerm, show (fun W i ↦ g W i - v i) '' 𝒞 = (· + -v) '' (g '' 𝒞) by
    ext; simp [Set.mem_image, sub_eq_add_neg, Pi.add_def, Pi.neg_def],
    empiricalRademacherComplexity_translate (x := (id : Fin n → Fin n)) hb (-v), ← radTerm]
private lemma radTerm_comp_lipschitz_le {ι : Type*} {n : ℕ} {𝒞 : Set ι} {g : ι → Fin n → ℝ}
    (hb : bddOn 𝒞 g) {L : ℝ} {φ : ℝ → ℝ} (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) :
    radTerm 𝒞 (fun W i ↦ φ (g W i)) ≤ L * radTerm 𝒞 g := by
  simpa only [radTerm, Set.image_image, id_eq] using
    empiricalRademacherComplexity_comp_lipschitz_le (x := id) hb (lipschitz_nonneg hφ) φ hφ
private lemma bdd_lipschitz_comp {ι : Type*} {n : ℕ} {𝒞 : Set ι} {g : ι → Fin n → ℝ}
    (hb : bddOn 𝒞 g) {φ : ℝ → ℝ} {L : ℝ} (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) :
    bddOn 𝒞 (fun W i ↦ φ (g W i)) := by
  obtain ⟨C, hC⟩ := hb; refine ⟨|φ 0| + L * max C 0, ?_⟩; rintro _ ⟨W, hW, rfl⟩ i
  let y := g W i; have hsub : |φ y - φ 0| ≤ L * |y| := by simpa using hφ y 0
  have htri : |φ y| ≤ |φ 0| + |φ y - φ 0| := by simpa using abs_add_le (φ 0) (φ y - φ 0)
  exact htri.trans (add_le_add le_rfl (hsub.trans (mul_le_mul_of_nonneg_left
    ((hC _ (mem_image_of_mem _ hW) i).trans (le_max_left _ _)) (lipschitz_nonneg hφ))))
private lemma bdd_sum {ι κ : Type*} [Fintype κ] {n : ℕ} {𝒞 : Set ι} {g : κ → ι → Fin n → ℝ}
    (hb : ∀ k, bddOn 𝒞 (g k)) : bddOn 𝒞 (fun W i ↦ ∑ k : κ, g k W i) := by
  choose C hC using hb; refine ⟨∑ k, C k, fun _ ⟨W, hW, h⟩ i ↦ h ▸ (Finset.abs_sum_le_sum_abs _ _
    ).trans (Finset.sum_le_sum fun k _ ↦ hC k _ (mem_image_of_mem _ hW) i)⟩
private lemma bdd_const_mul {ι : Type*} {n : ℕ} {𝒞 : Set ι} (c : ℝ) {g : ι → Fin n → ℝ}
    (hb : bddOn 𝒞 g) : bddOn 𝒞 (fun W i ↦ c * g W i) := by
  obtain ⟨C, hC⟩ := hb; refine ⟨|c| * max C 0, ?_⟩; rintro _ ⟨W, hW, rfl⟩ i; dsimp only
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left
    ((hC _ (mem_image_of_mem _ hW) i).trans (le_max_left _ _)) (abs_nonneg c)
private lemma abs_inner_hiddenAct_le {p d : ℕ} (u : HiddenVec p) (ψ : ℝ → ℝ) (W : WMat)
    (z : SpaceTimeVec d) {K : ℝ} (hK : ∀ q, |ψ ⟪rowVec W q, z⟫| ≤ K) :
    |⟪u, hiddenAct ψ W z⟫| ≤ l1NormHidden u * K := by
  rw [PiLp.inner_apply, l1NormHidden_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [RCLike.inner_apply, conj_trivial, hiddenAct_apply, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hK q) (abs_nonneg _)
private lemma bdd_inner_hiddenAct {p d n : ℕ} {𝒞 : Set (WeightMat p d)}
    (hrow : ∃ Bw, ∀ W ∈ 𝒞, ∀ q, ‖rowVec W q‖ ≤ Bw) (Z : Fin n → SpaceTimeVec d) {φ : ℝ → ℝ}
    {Lφ B : ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ Lφ * |x - y|) {f : WeightMat p d → HiddenVec p}
    (hf : ∀ W ∈ 𝒞, l1NormHidden (f W) ≤ B) : bddOn 𝒞 (fun W i ↦ ⟪f W, hiddenAct φ W (Z i)⟫) := by
  obtain ⟨Bw, hBw⟩ := hrow; have hLφ := lipschitz_nonneg hφ
  refine ⟨max B 0 * (|φ 0| + Lφ * (max Bw 0 * ∑ j, ‖Z j‖)), ?_⟩; rintro _ ⟨W, hW, rfl⟩ i
  have hZ := Finset.single_le_sum (fun j _ ↦ norm_nonneg (Z j)) (Finset.mem_univ i)
  refine (abs_inner_hiddenAct_le (f W) φ W (Z i) fun q ↦ ?_).trans
    (mul_le_mul_of_nonneg_right ((hf W hW).trans (le_max_left B 0)) (by positivity))
  let t := ⟪rowVec W q, Z i⟫; have hsub : |φ t - φ 0| ≤ Lφ * |t| := by simpa using hφ t 0
  have htri : |φ t| ≤ |φ 0| + |φ t - φ 0| := by simpa using abs_add_le (φ 0) (φ t - φ 0)
  exact htri.trans (add_le_add le_rfl (hsub.trans (mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul ((hBw W hW q).trans (le_max_left _ _)) hZ
      (norm_nonneg _) (le_max_right _ _))) hLφ)))
private lemma bdd_convective_hiddenAct {p d n : ℕ} {𝒞 : Set (WeightMat p d)}
    (Z : Fin n → SpaceTimeVec d) {φ₁ φ₂ : ℝ → ℝ} {Bφ₁ Bφ₂ B : ℝ} (hBφ₁ : ∀ x, |φ₁ x| ≤ Bφ₁)
    (hBφ₂ : ∀ x, |φ₂ x| ≤ Bφ₂) {f : Fin d → WeightMat p d → HiddenVec p}
    {a : Fin d → HiddenVec p} (hf : ∀ W ∈ 𝒞, (∑ m, ∑ q₁, ∑ q₂, |f m W q₁| * |a m q₂|) ≤ B) :
    bddOn 𝒞 (fun W i ↦ ∑ m, ⟪f m W, hiddenAct φ₁ W (Z i)⟫ * ⟪a m, hiddenAct φ₂ W (Z i)⟫) := by
  have hB₁_nn := (abs_nonneg _).trans (hBφ₁ 0); have hB₂_nn := (abs_nonneg _).trans (hBφ₂ 0)
  refine ⟨max B 0 * (Bφ₁ * Bφ₂), ?_⟩; rintro _ ⟨W, hW, rfl⟩ i
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ ↦ ?_).trans
    ((Finset.sum_mul _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right ((hf W hW).trans (le_max_left B 0)) (mul_nonneg hB₁_nn hB₂_nn))))
  rw [abs_mul, ← Finset.sum_mul_sum, ← l1NormHidden_def, ← l1NormHidden_def]
  exact (mul_le_mul (abs_inner_hiddenAct_le _ φ₁ W (Z i) fun _ ↦ hBφ₁ _)
    (abs_inner_hiddenAct_le _ φ₂ W (Z i) fun _ ↦ hBφ₂ _) (abs_nonneg _)
    (mul_nonneg (l1NormHidden_nonneg _) hB₁_nn)).trans_eq (by ring)
private lemma radTerm_linear_le {p d n : ℕ} (hp : 0 < p) (hn : 0 < n) {𝒞 : Set (WeightMat p d)}
    (h0 : 0 ∈ 𝒞) (hrow : ∃ Bw, ∀ W ∈ 𝒞, ∀ q, ‖rowVec W q‖ ≤ Bw) (Z : Fin n → SpaceTimeVec d)
    (φ : ℝ → ℝ) {Lφ B : ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ Lφ * |x - y|)
    (f : WeightMat p d → HiddenVec p) (hf : ∀ W ∈ 𝒞, l1NormHidden (f W) ≤ B) :
    radTerm 𝒞 (fun W i ↦ ⟪f W, hiddenAct φ W (Z i)⟫) ≤ (2 * B * Lφ / (n : ℝ)) *
      (𝔼 ε : Fin n → ℤˣ, sSup ((fun w ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' rowSpace 𝒞)) +
      B * |φ 0| / √(n : ℝ) :=
  (radTerm_eq_expect 𝒞 _).trans_le <| pinn_linear_contraction_le hp hn h0 hrow Z φ hφ rfl f hf
private lemma radTerm_convective_le {p d n : ℕ} (hp : 0 < p) (hn : 0 < n)
    {𝒞 : Set (WeightMat p d)} (h0 : 0 ∈ 𝒞) (hrow : ∃ Bw, ∀ W ∈ 𝒞, ∀ q, ‖rowVec W q‖ ≤ Bw)
    (Z : Fin n → SpaceTimeVec d) (φ₁ φ₂ : ℝ → ℝ) {Lφ₁ Lφ₂ Bφ₁ Bφ₂ B : ℝ}
    (hφ₁ : ∀ x y, |φ₁ x - φ₁ y| ≤ Lφ₁ * |x - y|) (hφ₂ : ∀ x y, |φ₂ x - φ₂ y| ≤ Lφ₂ * |x - y|)
    (hBφ₁ : ∀ x, |φ₁ x| ≤ Bφ₁) (hBφ₂ : ∀ x, |φ₂ x| ≤ Bφ₂) (hB : 0 ≤ B)
    (f : Fin d → WeightMat p d → HiddenVec p) (a : Fin d → HiddenVec p)
    (hf : ∀ W ∈ 𝒞, (∑ m, ∑ q₁, ∑ q₂, |f m W q₁| * |a m q₂|) ≤ B) :
    radTerm 𝒞 (fun W i ↦ ∑ m, ⟪f m W, hiddenAct φ₁ W (Z i)⟫ * ⟪a m, hiddenAct φ₂ W (Z i)⟫) ≤
      (4 * B * (Bφ₂ * Lφ₁ + Bφ₁ * Lφ₂) / (n : ℝ)) *
        (𝔼 ε : Fin n → ℤˣ, sSup ((fun w ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' rowSpace 𝒞)) +
      B * (2 * Bφ₁ * |φ₂ 0| + |φ₂ 0 * φ₁ 0|) / √(n : ℝ) := by
  have hB₁_nn : 0 ≤ Bφ₁ := (abs_nonneg _).trans (hBφ₁ 0)
  have hm (ε : ℤˣ) (u v : Fin d → ℝ) : ((ε : ℤ) : ℝ) * ∑ m, u m * v m =
      ∑ m, ((ε : ℤ) : ℝ) * u m * v m := by simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [radTerm_eq_expect]; simp_rw [hm]
  exact (pinn_convective_contraction_sharp_le hp hn h0 hrow Z φ₁ φ₂ hφ₁ hφ₂ (mul_comm _ _)
    hBφ₁ hBφ₂ f a hf).trans ((le_add_of_nonneg_right
      (by positivity : 0 ≤ B * (2 * Bφ₁ * |φ₂ 0|) / √(n : ℝ))).trans_eq (by ring))
private lemma expect_sSup_rowSpace_nonneg {p d n : ℕ} (hp : 0 < p) {𝒞 : Set (WeightMat p d)}
    (h0 : 0 ∈ 𝒞) (hrow : ∃ Bw, ∀ W ∈ 𝒞, ∀ q, ‖rowVec W q‖ ≤ Bw) (Z : Fin n → SpaceTimeVec d) :
    0 ≤ 𝔼 ε : Fin n → ℤˣ, sSup ((fun w ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' rowSpace 𝒞) := by
  obtain ⟨Bw, hBw⟩ := hrow; refine Finset.expect_nonneg fun ε _ ↦ ?_
  have hbd : BddAbove ((fun w ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' rowSpace 𝒞) := by
    refine ⟨∑ i, max Bw 0 * ‖Z i‖, ?_⟩; rintro _ ⟨w, ⟨W, hW, q, rfl⟩, rfl⟩
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_))
    have hz : |((ε i : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    rw [abs_mul, hz, one_mul]; exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hBw W hW q).trans (le_max_left _ _)) (norm_nonneg _))
  have hz0 : (∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪(0 : SpaceTimeVec d), Z i⟫) = 0 := by simp
  exact hz0.symm.le.trans (le_csSup hbd (mem_image_of_mem _ (zero_mem_rowSpace hp h0)))
private lemma nsRadConst1_sum_nonneg {d : ℕ} {ν lam0 Bf5 Lσ Lσ' Lσ'' Bσ Bσ' : ℝ} {σ : ℝ → ℝ}
    {Bf1 Bf2 Bf3 Bf4 : Fin d → ℝ} (hν : 0 ≤ ν) (hlam0 : 0 ≤ lam0)
    (hBf1 : ∀ k, 0 ≤ Bf1 k) (hBf2 : ∀ k, 0 ≤ Bf2 k) (hBf3 : ∀ k, 0 ≤ Bf3 k) (hBf4 : ∀ k, 0 ≤ Bf4 k)
    (hBf5 : 0 ≤ Bf5) (hLσ : ∀ x y, |σ x - σ y| ≤ Lσ * |x - y|)
    (hLσ' : ∀ x y, |deriv σ x - deriv σ y| ≤ Lσ' * |x - y|)
    (hLσ'' : ∀ x y, |deriv (deriv σ) x - deriv (deriv σ) y| ≤ Lσ'' * |x - y|)
    (hBσ : ∀ x, |σ x| ≤ Bσ) (hBσ' : ∀ x, |deriv σ x| ≤ Bσ') :
    0 ≤ nsRadConst1 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k) Bf5
      Lσ Lσ' Lσ'' Bσ Bσ' := nsRadConst1_nonneg hν hlam0 (Finset.sum_nonneg fun k _ ↦ hBf1 k)
    (Finset.sum_nonneg fun k _ ↦ hBf2 k) (Finset.sum_nonneg fun k _ ↦ hBf3 k)
    (Finset.sum_nonneg fun k _ ↦ hBf4 k) hBf5 (lipschitz_nonneg hLσ) (lipschitz_nonneg hLσ')
    (lipschitz_nonneg hLσ'') ((abs_nonneg _).trans (hBσ 0)) ((abs_nonneg _).trans (hBσ' 0))

/-! ### 3. Residual and Initial-Condition Rademacher Bounds -/

section ResidualBounds
variable {p d Nr : ℕ} (hp : 0 < p) (hNr : 0 < Nr) {ell σ : ℝ → ℝ}
  {L_ell ν lam0 Lσ Lσ' Lσ'' Bσ Bσ' : ℝ} (hν : 0 ≤ ν) (hlam0 : 0 ≤ lam0)
  (hell : ∀ x y, |ell x - ell y| ≤ L_ell * |x - y|)
  (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
  (hLσ : ∀ x y, |σ x - σ y| ≤ Lσ * |x - y|) (hLσ' : ∀ x y, |deriv σ x - deriv σ y| ≤ Lσ' * |x - y|)
  (hLσ'' : ∀ x y, |deriv (deriv σ) x - deriv (deriv σ) y| ≤ Lσ'' * |x - y|)
  (hBσ : ∀ x, |σ x| ≤ Bσ) (hBσ' : ∀ x, |deriv σ x| ≤ Bσ')
  (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p) {Bf1 Bf2 Bf3 Bf4 : Fin d → ℝ} {Bf5 : ℝ}
  (hBf1 : ∀ k, 0 ≤ Bf1 k) (hBf2 : ∀ k, 0 ≤ Bf2 k) (hBf3 : ∀ k, 0 ≤ Bf3 k) (hBf4 : ∀ k, 0 ≤ Bf4 k)
  (hBf5 : 0 ≤ Bf5)
include hp hNr hν hlam0 hell hσ hσ' hLσ hLσ' hLσ'' hBσ hBσ' hBf1 hBf2 hBf3 hBf4 hBf5
/-- Empirical Rademacher complexity bound for the PDE residual loss over `coordWeightClass`. -/
theorem empiricalRademacherComplexity_residualLoss_coordWeightClass_le
    (hrow : ∃ Bw, ∀ W ∈ coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5, ∀ q, ‖rowVec W q‖ ≤ Bw)
    (Sr : Fin Nr → SpacePoint d × ℝ) :
    empiricalRademacherComplexity ((fun h ↦ residualLoss ell ν lam0 h) ''
      (pinnNet σ A₁ a₂ '' coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5)) Sr ≤
      (L_ell * nsRadConst1 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k) Bf5
          Lσ Lσ' Lσ'' Bσ Bσ' / (Nr : ℝ)) * (𝔼 ε : Fin Nr → ℤˣ, sSup ((fun w ↦ ∑ i : Fin Nr,
          ((ε i : ℤ) : ℝ) * ⟪w, toSpaceTime (Sr i).1 (Sr i).2⟫) ''
            rowSpace (coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5))) +
      L_ell * nsRadConst2 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k) Bf5 Bσ'
          (σ 0) (deriv σ 0) (deriv (deriv σ) 0) / √(Nr : ℝ) := by
  let 𝒞 := coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5; let Z i := toSpaceTime (Sr i).1 (Sr i).2
  have h0 : 0 ∈ 𝒞 := zero_mem_coordWeightClass A₁ a₂ hBf1 hBf2 hBf3 hBf4 hBf5
  let R_lin := 𝔼 ε : Fin Nr → ℤˣ, sSup ((fun w ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪w, Z i⟫) '' rowSpace 𝒞)
  let t1 (k : Fin d) (W : WMat) i := ⟪coordWeightFun1 A₁ k W, hiddenAct (deriv σ) W (Z i)⟫
  let t2 (k : Fin d) (W : WMat) i := ∑ m : Fin d,
    ⟪coordWeightFun2 A₁ k m W, hiddenAct (deriv σ) W (Z i)⟫ * ⟪velRow A₁ m, hiddenAct σ W (Z i)⟫
  let t3 (k : Fin d) (W : WMat) i := ⟪coordWeightFun3 a₂ k W, hiddenAct (deriv σ) W (Z i)⟫
  let t4 (k : Fin d) (W : WMat) i := ⟪coordWeightFun4 A₁ k W, hiddenAct (deriv (deriv σ)) W (Z i)⟫
  let part (k : Fin d) : Fin 4 → WMat → Fin Nr → ℝ := ![t1 k, t2 k, t3 k, fun W i ↦ -ν * t4 k W i]
  let mom (k : Fin d) (W : WMat) (i : Fin Nr) := ∑ s : Fin 4, part k s W i
  let divg (W : WMat) (i : Fin Nr) := ⟪weightFun5 A₁ W, hiddenAct (deriv σ) W (Z i)⟫
  have hb_part : ∀ k (s : Fin 4), bddOn 𝒞 (part k s) := fun k s ↦ by
    fin_cases s
    · exact bdd_inner_hiddenAct hrow Z hLσ' fun W hW ↦ (mem_coordWeightClass_iff.mp hW).1 k
    · exact bdd_convective_hiddenAct Z hBσ' hBσ fun W hW ↦ by
        simpa only [velRow_apply] using (mem_coordWeightClass_iff.mp hW).2.1 k
    · exact bdd_inner_hiddenAct hrow Z hLσ' fun W hW ↦ (mem_coordWeightClass_iff.mp hW).2.2.1 k
    · exact bdd_const_mul (-ν) (bdd_inner_hiddenAct hrow Z hLσ''
        fun W hW ↦ (mem_coordWeightClass_iff.mp hW).2.2.2.1 k)
  have hbmom : ∀ k, bddOn 𝒞 (mom k) := fun k ↦ bdd_sum (hb_part k)
  have hbdiv := bdd_inner_hiddenAct hrow Z hLσ' fun W hW ↦ (mem_coordWeightClass_iff.mp hW).2.2.2.2
  rw [empRad_image_eq_radTerm, show (fun W i ↦ residualLoss ell ν lam0 (pinnNet σ A₁ a₂ W) (Sr i)) =
      fun W i ↦ (∑ k : Fin d, ell (mom k W i)) + lam0 * ell (divg W i) by
    ext W i; rw [residualLoss_pinnNet_eq_coordWeightFun hσ hσ']; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ congrArg ell
      (by simp [mom, part, Fin.sum_univ_four, t1, t2, t3, t4, Z]; ring)]
  have hsplit_top : radTerm 𝒞 (fun W i ↦ (∑ k : Fin d, ell (mom k W i)) + lam0 * ell (divg W i)) ≤
      L_ell * ((∑ k : Fin d, radTerm 𝒞 (mom k)) + lam0 * radTerm 𝒞 divg) := by
    have hs1 := radTerm_add_le ⟨0, h0⟩ (bdd_sum fun k ↦ bdd_lipschitz_comp (hbmom k) hell)
      (bdd_const_mul lam0 (bdd_lipschitz_comp hbdiv hell))
    have hs2 := (radTerm_sum_le ⟨0, h0⟩ fun k ↦ bdd_lipschitz_comp (hbmom k) hell).trans
      ((Finset.sum_le_sum fun k _ ↦ radTerm_comp_lipschitz_le (hbmom k) hell).trans_eq
        (Finset.mul_sum _ _ _).symm)
    rw [radTerm_const_mul 𝒞 hlam0] at hs1
    linarith [mul_le_mul_of_nonneg_left (radTerm_comp_lipschitz_le hbdiv hell) hlam0]
  have hmom_k : ∀ k : Fin d, radTerm 𝒞 (mom k) ≤
      ((2 * Bf1 k * Lσ' + 4 * Bf2 k * (Bσ * Lσ' + Bσ' * Lσ) + 2 * Bf3 k * Lσ' +
          2 * ν * Bf4 k * Lσ'') / (Nr : ℝ)) * R_lin +
        (Bf1 k * |deriv σ 0| + Bf2 k * (2 * Bσ' * |σ 0| + |σ 0 * deriv σ 0|) +
          Bf3 k * |deriv σ 0| + ν * Bf4 k * |deriv (deriv σ) 0|) / √(Nr : ℝ) := fun k ↦ by
    have hs := radTerm_sum_le ⟨0, h0⟩ (hb_part k); rw [Fin.sum_univ_four] at hs
    have hsk : radTerm 𝒞 (mom k) ≤
        radTerm 𝒞 (t1 k) + radTerm 𝒞 (t2 k) + radTerm 𝒞 (t3 k) + ν * radTerm 𝒞 (t4 k) := by
      simpa only [part, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        radTerm_neg_const_mul 𝒞 hν (t4 k), add_assoc] using hs
    have hc1 := radTerm_linear_le hp hNr h0 hrow Z (deriv σ) hLσ' (coordWeightFun1 A₁ k)
      fun W hW ↦ (mem_coordWeightClass_iff.mp hW).1 k
    have hc2 := radTerm_convective_le hp hNr h0 hrow Z (deriv σ) σ hLσ' hLσ hBσ' hBσ (hBf2 k)
      (coordWeightFun2 A₁ k) (velRow A₁) fun W hW ↦ by
        simpa only [velRow_apply] using (mem_coordWeightClass_iff.mp hW).2.1 k
    have hc3 := radTerm_linear_le hp hNr h0 hrow Z (deriv σ) hLσ' (coordWeightFun3 a₂ k)
      fun W hW ↦ (mem_coordWeightClass_iff.mp hW).2.2.1 k
    have hc4 := mul_le_mul_of_nonneg_left (radTerm_linear_le hp hNr h0 hrow Z (deriv (deriv σ))
      hLσ'' (coordWeightFun4 A₁ k) fun W hW ↦ (mem_coordWeightClass_iff.mp hW).2.2.2.1 k) hν
    exact (hsk.trans (add_le_add (add_le_add (add_le_add hc1 hc2) hc3) hc4)).trans_eq
      (by dsimp only [R_lin]; ring)
  have hdiv_bd := mul_le_mul_of_nonneg_left (radTerm_linear_le hp hNr h0 hrow Z (deriv σ) hLσ'
    (weightFun5 A₁) fun W hW ↦ (mem_coordWeightClass_iff.mp hW).2.2.2.2) hlam0
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hmom_k k
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  exact hsplit_top.trans ((mul_le_mul_of_nonneg_left (add_le_add hs hdiv_bd)
    (lipschitz_nonneg hell)).trans_eq
      (by dsimp only [R_lin, Z, 𝒞]; rw [nsRadConst1_def, nsRadConst2_def]; ring))
/-- Empirical sample-norm bound for the PDE residual loss over `coordWeightClass`. -/
theorem empiricalRademacherComplexity_residualLoss_coordWeightClass_le_norm {Bw : ℝ}
    (hBw : ∀ W ∈ coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5, ∀ q, ‖rowVec W q‖ ≤ Bw)
    (Sr : Fin Nr → SpacePoint d × ℝ) :
    empiricalRademacherComplexity ((fun h ↦ residualLoss ell ν lam0 h) ''
      (pinnNet σ A₁ a₂ '' coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5)) Sr ≤
      (L_ell * Bw * nsRadConst1 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k) Bf5
          Lσ Lσ' Lσ'' Bσ Bσ' / (Nr : ℝ)) * √(∑ i : Fin Nr, ‖toSpaceTime (Sr i).1 (Sr i).2‖ ^ 2) +
      L_ell * nsRadConst2 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k) Bf5 Bσ'
          (σ 0) (deriv σ 0) (deriv (deriv σ) 0) / √(Nr : ℝ) := by
  have h0 := zero_mem_coordWeightClass A₁ a₂ hBf1 hBf2 hBf3 hBf4 hBf5
  have hC₁_nn := nsRadConst1_sum_nonneg hν hlam0 hBf1 hBf2 hBf3 hBf4 hBf5 hLσ hLσ' hLσ'' hBσ hBσ'
  have hlin := expect_sSup_linear_rademacher_le ⟨0, zero_mem_rowSpace hp h0⟩
    (row_bound_nonneg hp h0 hBw) (by rintro w ⟨W, hW, q, rfl⟩; exact hBw W hW q)
    (fun i : Fin Nr ↦ toSpaceTime (Sr i).1 (Sr i).2)
  exact (empiricalRademacherComplexity_residualLoss_coordWeightClass_le hp hNr hν hlam0 hell
    hσ hσ' hLσ hLσ' hLσ'' hBσ hBσ' A₁ a₂ hBf1 hBf2 hBf3 hBf4 hBf5 ⟨Bw, hBw⟩ Sr).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hlin
      (div_nonneg (mul_nonneg (lipschitz_nonneg hell) hC₁_nn) (Nat.cast_nonneg Nr)))
      le_rfl).trans_eq (by ring))
/-- Population Rademacher complexity bound for the PDE residual loss over `coordWeightClass`. -/
theorem residualRademacherComplexity_coordWeightClass_le {Bw Cz : ℝ}
    {D₁ : Measure (SpacePoint d × ℝ)} [IsProbabilityMeasure D₁] (hD₁ : HasInteriorMomentBound D₁ Cz)
    (hBw : ∀ W ∈ coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5, ∀ q, ‖rowVec W q‖ ≤ Bw) :
    residualRademacherComplexity Nr ell ν lam0 D₁
      (pinnNet σ A₁ a₂ '' coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5) ≤
      L_ell * (Bw * Cz * nsRadConst1 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k)
          Bf5 Lσ Lσ' Lσ'' Bσ Bσ' +
        nsRadConst2 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k) Bf5 Bσ'
          (σ 0) (deriv σ 0) (deriv (deriv σ) 0)) / √(Nr : ℝ) := by
  let 𝒞 := coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5
  have h0 := zero_mem_coordWeightClass A₁ a₂ hBf1 hBf2 hBf3 hBf4 hBf5
  have hBw_nn := row_bound_nonneg hp h0 hBw
  have hw : ∀ w ∈ rowSpace 𝒞, ‖w‖ ≤ Bw := by rintro w ⟨W, hW, q, rfl⟩; exact hBw W hW q
  have hC₁_nn := nsRadConst1_sum_nonneg hν hlam0 hBf1 hBf2 hBf3 hBf4 hBf5 hLσ hLσ' hLσ'' hBσ hBσ'
  have hint_lhs := integrable_empiricalRademacherComplexity_of_envelope (κ := Fin Nr) D₁
    (hasCountablePointwiseDense_residualLoss_pinnNet_of_lipschitz hell hσ hσ' hLσ'' ν lam0 A₁ a₂ 𝒞)
    (by rintro _ ⟨_, ⟨W, _, rfl⟩, rfl⟩
        exact measurable_residualLoss_pinnNet_of_lipschitz hell hσ hσ' hLσ'' ν lam0 A₁ a₂ W)
    (exists_integrable_envelope_residualLoss_image hD₁ hell hσ hσ' hBσ hBσ' hLσ'' ν lam0 A₁ a₂ hBw)
  have hint_lin := integrable_expect_sSup_linear_rademacher_interior (Nr := Nr)
    ⟨0, zero_mem_rowSpace hp h0⟩ hBw_nn hw D₁ hD₁
  rw [residualRademacherComplexity_def, populationRademacherComplexity_def]
  refine (integral_mono hint_lhs ((hint_lin.const_mul _).add (integrable_const _)) fun Sr ↦
      empiricalRademacherComplexity_residualLoss_coordWeightClass_le hp hNr hν hlam0 hell
        hσ hσ' hLσ hLσ' hLσ'' hBσ hBσ' A₁ a₂ hBf1 hBf2 hBf3 hBf4 hBf5 ⟨Bw, hBw⟩ Sr).trans ?_
  dsimp only [Pi.add_apply]; rw [integral_add (hint_lin.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (integral_expect_sSup_linear_rademacher_interior_le ⟨0, zero_mem_rowSpace hp h0⟩ hBw_nn hw
      D₁ hD₁) (div_nonneg (mul_nonneg (lipschitz_nonneg hell) hC₁_nn) (Nat.cast_nonneg Nr)))
    le_rfl).trans_eq (by rw [div_mul_sqrt_cancel (Nat.cast_pos.mpr hNr)]; ring)
end ResidualBounds

section InitialBounds
variable {p d N0 : ℕ} (hp : 0 < p) (hN0 : 0 < N0) {ell σ : ℝ → ℝ} {L_ell lam1 Lσ Ba : ℝ}
  (hlam1 : 0 ≤ lam1) (hell : ∀ x y, |ell x - ell y| ≤ L_ell * |x - y|)
  (hLσ : ∀ x y, |σ x - σ y| ≤ Lσ * |x - y|)
include hp hN0 hlam1 hell hLσ
/-- Empirical Rademacher bound for the initial-condition loss over `pinnNet σ A₁ a₂ '' 𝒞`. -/
theorem empiricalRademacherComplexity_initialLoss_pinnNet_le
    (f₀ : SpacePoint d → SpacePoint d) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    {𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)} (h0 : (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) ∈ 𝒞)
    (hrow : ∃ Bw, ∀ W ∈ 𝒞, ∀ q, ‖rowVec W q‖ ≤ Bw)
    (hBa : (∑ k : Fin d, l1NormHidden (velRow A₁ k)) ≤ Ba) (S0 : Fin N0 → SpacePoint d) :
    empiricalRademacherComplexity ((fun h ↦ initialLoss ell lam1 f₀ h) '' (pinnNet σ A₁ a₂ '' 𝒞))
        S0 ≤ (2 * lam1 * L_ell * Lσ * Ba / (N0 : ℝ)) * (𝔼 ε : Fin N0 → ℤˣ,
        sSup ((fun w ↦ ∑ j : Fin N0, ((ε j : ℤ) : ℝ) * ⟪w, toSpaceTime (S0 j) 0⟫) '' rowSpace 𝒞)) +
      lam1 * L_ell * Ba * |σ 0| / √(N0 : ℝ) := by
  have hL_ell := lipschitz_nonneg hell; have hLσ_nn := lipschitz_nonneg hLσ
  let Z0 j := toSpaceTime (S0 j) 0; have hR_nn := expect_sSup_rowSpace_nonneg hp h0 hrow Z0
  let u k (W : WMat) j := ⟪velRow A₁ k, hiddenAct σ W (Z0 j)⟫; let g k W j := u k W j - f₀ (S0 j) k
  have hbu k : bddOn 𝒞 (u k) := bdd_inner_hiddenAct hrow Z0 hLσ (B := _) fun _ _ ↦ le_rfl
  have hbg k : bddOn 𝒞 (g k) := by
    obtain ⟨C, hC⟩ := hbu k; refine ⟨C + ∑ j, |f₀ (S0 j) k|, ?_⟩; rintro _ ⟨W, hW, rfl⟩ j
    exact (abs_sub _ _).trans (add_le_add (hC _ (mem_image_of_mem _ hW) j)
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (f₀ (S0 i) k)) (Finset.mem_univ j)))
  rw [empRad_image_eq_radTerm, show (fun W j ↦ initialLoss ell lam1 f₀ (pinnNet σ A₁ a₂ W) (S0 j)) =
      fun W j ↦ lam1 * ∑ k : Fin d, ell (g k W j) from
    funext fun W ↦ funext fun j ↦ initialLoss_pinnNet_eq σ ell lam1 f₀ A₁ a₂ W (S0 j),
    radTerm_const_mul 𝒞 hlam1]
  have hsum_ell : radTerm 𝒞 (fun W j ↦ ∑ k, ell (g k W j)) ≤ L_ell * ∑ k, radTerm 𝒞 (u k) :=
    (radTerm_sum_le ⟨0, h0⟩ fun k ↦ bdd_lipschitz_comp (hbg k) hell).trans ((Finset.sum_le_sum
      fun k _ ↦ (radTerm_comp_lipschitz_le (hbg k) hell).trans_eq
        (congrArg (L_ell * ·) (radTerm_sub_free (hbu k) _))).trans_eq (Finset.mul_sum ..).symm)
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    radTerm_linear_le hp hN0 h0 hrow Z0 σ hLσ (fun _ ↦ velRow A₁ k) fun _ _ ↦ le_rfl
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  have hsum_u : (∑ k, radTerm 𝒞 (u k)) ≤ (2 * Ba * Lσ / (N0 : ℝ)) *
      (𝔼 ε : Fin N0 → ℤˣ, sSup ((fun w ↦ ∑ j, ((ε j : ℤ) : ℝ) * ⟪w, Z0 j⟫) '' rowSpace 𝒞)) +
      Ba * |σ 0| / √(N0 : ℝ) := hs.trans (add_le_add (by gcongr) (by gcongr))
  exact (mul_le_mul_of_nonneg_left
    (hsum_ell.trans (mul_le_mul_of_nonneg_left hsum_u hL_ell)) hlam1).trans_eq (by ring)
/-- Population Rademacher bound for the initial-condition loss over `pinnNet σ A₁ a₂ '' 𝒞`. -/
theorem initialRademacherComplexity_pinnNet_le {Bσ Bw Cz0 : ℝ} (hBσ : ∀ x, |σ x| ≤ Bσ)
    {D₂ : Measure (SpacePoint d)} [IsProbabilityMeasure D₂] (hD₂ : HasInitialMomentBound D₂ Cz0)
    {f₀ : SpacePoint d → SpacePoint d} (hf₀_meas : Measurable f₀) (hf₀_int : Integrable f₀ D₂)
    (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    {𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)} (h0 : (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) ∈ 𝒞)
    (hBw : ∀ W ∈ 𝒞, ∀ q, ‖rowVec W q‖ ≤ Bw) (hBa : (∑ k : Fin d, l1NormHidden (velRow A₁ k)) ≤ Ba) :
    initialRademacherComplexity N0 ell lam1 f₀ D₂ (pinnNet σ A₁ a₂ '' 𝒞) ≤
      lam1 * L_ell * Ba * (2 * Bw * Cz0 * Lσ + |σ 0|) / √(N0 : ℝ) := by
  have hBw_nn := row_bound_nonneg hp h0 hBw; have hσ_cont := continuous_of_lipschitz hLσ
  have hL_ell := lipschitz_nonneg hell; have hLσ_nn := lipschitz_nonneg hLσ
  have hBa_nn : 0 ≤ Ba := (Finset.sum_nonneg fun _ _ ↦ l1NormHidden_nonneg _).trans hBa
  have hw : ∀ w ∈ rowSpace 𝒞, ‖w‖ ≤ Bw := by rintro w ⟨W, hW, q, rfl⟩; exact hBw W hW q
  have hint_lhs := integrable_empiricalRademacherComplexity_of_envelope (κ := Fin N0) D₂
    (hasCountablePointwiseDense_initialLoss_pinnNet_of_lipschitz hell hσ_cont lam1 f₀ A₁ a₂ 𝒞)
    (by rintro _ ⟨_, ⟨W, _, rfl⟩, rfl⟩
        exact measurable_initialLoss_pinnNet_of_lipschitz hell hσ_cont hf₀_meas lam1 A₁ a₂ W)
    (exists_integrable_envelope_initialLoss_image hf₀_int hell hBσ lam1 A₁ a₂ 𝒞)
  have hint_lin := integrable_expect_sSup_linear_rademacher_initial (N0 := N0)
    ⟨0, zero_mem_rowSpace hp h0⟩ hBw_nn hw D₂ hD₂
  rw [initialRademacherComplexity_def, populationRademacherComplexity_def]
  refine (integral_mono hint_lhs ((hint_lin.const_mul _).add (integrable_const _)) fun S0 ↦
      empiricalRademacherComplexity_initialLoss_pinnNet_le hp hN0 hlam1 hell hLσ f₀ A₁ a₂
        h0 ⟨Bw, hBw⟩ hBa S0).trans ?_
  dsimp only [Pi.add_apply]; rw [integral_add (hint_lin.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (integral_expect_sSup_linear_rademacher_initial_le ⟨0, zero_mem_rowSpace hp h0⟩ hBw_nn hw
      D₂ hD₂) (by positivity)) le_rfl).trans_eq
    (by rw [div_mul_sqrt_cancel (Nat.cast_pos.mpr hN0)]; ring)
end InitialBounds

/-! ### 4. Main Generalization Bounds and Sample Complexity -/

private lemma div_sqrt_le_half_of_sq_le {A ε : ℝ} {N : ℕ} (hε : 0 < ε) (hN : 0 < N)
    (hsq : (2 * A / ε) ^ 2 ≤ (N : ℝ)) : A / √(N : ℝ) ≤ ε / 2 := by
  have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hmul : 2 * A ≤ √(N : ℝ) * ε := (div_le_iff₀ hε).mp (Real.le_sqrt_of_sq_le hsq)
  rw [div_le_iff₀ hsqrt_pos]; linarith
/-- Positive integer interior collocation sample schedule $N_r(\varepsilon)$. -/
def minInteriorSamples (δ Bw Cz C₁ C₂ ε : ℝ) : ℕ :=
  max 1 ⌈16 * δ ^ 2 * (Bw * Cz * C₁ + C₂) ^ 2 / ε ^ 2⌉₊
lemma minInteriorSamples_def (δ Bw Cz C₁ C₂ ε : ℝ) : minInteriorSamples δ Bw Cz C₁ C₂ ε =
    max 1 ⌈16 * δ ^ 2 * (Bw * Cz * C₁ + C₂) ^ 2 / ε ^ 2⌉₊ := rfl
/-- Strict positivity of `minInteriorSamples`. -/
theorem minInteriorSamples_pos (δ Bw Cz C₁ C₂ ε : ℝ) : 0 < minInteriorSamples δ Bw Cz C₁ C₂ ε :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)
/-- Real lower bound satisfied by `minInteriorSamples`. -/
theorem le_cast_minInteriorSamples (δ Bw Cz C₁ C₂ ε : ℝ) :
    16 * δ ^ 2 * (Bw * Cz * C₁ + C₂) ^ 2 / ε ^ 2 ≤ (minInteriorSamples δ Bw Cz C₁ C₂ ε : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
/-- Positive integer initial-condition collocation sample schedule $N_0(\varepsilon)$. -/
def minInitialSamples (lam1 δ Ba Bw Cz0 Lσ c0 ε : ℝ) : ℕ :=
  max 1 ⌈64 * lam1 ^ 2 * δ ^ 2 * Ba ^ 2 * (Bw * Cz0 * Lσ + |c0|) ^ 2 / ε ^ 2⌉₊
lemma minInitialSamples_def (lam1 δ Ba Bw Cz0 Lσ c0 ε : ℝ) :
    minInitialSamples lam1 δ Ba Bw Cz0 Lσ c0 ε =
      max 1 ⌈64 * lam1 ^ 2 * δ ^ 2 * Ba ^ 2 * (Bw * Cz0 * Lσ + |c0|) ^ 2 / ε ^ 2⌉₊ := rfl
/-- Strict positivity of `minInitialSamples`. -/
theorem minInitialSamples_pos (lam1 δ Ba Bw Cz0 Lσ c0 ε : ℝ) :
    0 < minInitialSamples lam1 δ Ba Bw Cz0 Lσ c0 ε := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
/-- Real lower bound satisfied by `minInitialSamples`. -/
theorem le_cast_minInitialSamples (lam1 δ Ba Bw Cz0 Lσ c0 ε : ℝ) :
    64 * lam1 ^ 2 * δ ^ 2 * Ba ^ 2 * (Bw * Cz0 * Lσ + |c0|) ^ 2 / ε ^ 2 ≤
      (minInitialSamples lam1 δ Ba Bw Cz0 Lσ c0 ε : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

section GeneralPINN
variable {p d : ℕ} (hp : 0 < p) {δ ν lam0 lam1 : ℝ} (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
  (hlam0 : 0 ≤ lam0) (hlam1 : 0 ≤ lam1) {D₁ : Measure (SpacePoint d × ℝ)}
  [IsProbabilityMeasure D₁] {D₂ : Measure (SpacePoint d)} [IsProbabilityMeasure D₂] {Cz Cz0 : ℝ}
  (hD₁ : HasInteriorMomentBound D₁ Cz) (hD₂ : HasInitialMomentBound D₂ Cz0)
  {f₀ : SpacePoint d → SpacePoint d} (hf₀_meas : Measurable f₀) (hf₀_int : Integrable f₀ D₂)
  (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p) {Bf1 Bf2 Bf3 Bf4 : Fin d → ℝ} {Bf5 Bw Ba : ℝ}
  (hBf1 : ∀ k, 0 ≤ Bf1 k) (hBf2 : ∀ k, 0 ≤ Bf2 k) (hBf3 : ∀ k, 0 ≤ Bf3 k) (hBf4 : ∀ k, 0 ≤ Bf4 k)
  (hBf5 : 0 ≤ Bf5) (hBw : ∀ W ∈ coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5, ∀ q, ‖rowVec W q‖ ≤ Bw)
  (hBa : (∑ k : Fin d, l1NormHidden (velRow A₁ k)) ≤ Ba)
include hp hδ hν hlam0 hlam1 hD₁ hD₂ hf₀_meas hf₀_int hBf1 hBf2 hBf3 hBf4 hBf5 hBw hBa

section SmoothActivation
variable {σ : ℝ → ℝ} {Lσ Lσ' Lσ'' Bσ Bσ' : ℝ}
  (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
  (hLσ : ∀ x y, |σ x - σ y| ≤ Lσ * |x - y|) (hLσ' : ∀ x y, |deriv σ x - deriv σ y| ≤ Lσ' * |x - y|)
  (hLσ'' : ∀ x y, |deriv (deriv σ) x - deriv (deriv σ) y| ≤ Lσ'' * |x - y|)
  (hBσ : ∀ x, |σ x| ≤ Bσ) (hBσ' : ∀ x, |deriv σ x| ≤ Bσ')
include hσ hσ' hLσ hLσ' hLσ'' hBσ hBσ'
/-- Sharp repaired Huber-loss PINN expected generalization error bound over `coordWeightClass`. -/
theorem pinn_generalization_bound_repaired_sharp {Nr N0 : ℕ} (hNr : 0 < Nr) (hN0 : 0 < N0) :
    pinnExpectedGeneralizationError Nr N0 (huberLoss δ) ν lam0 lam1 f₀ D₁ D₂
      (pinnNet σ A₁ a₂ '' coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5) ≤
      2 * δ * (Bw * Cz * nsRadConst1 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k)
          Bf5 Lσ Lσ' Lσ'' Bσ Bσ' +
        nsRadConst2 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k) Bf5 Bσ'
          (σ 0) (deriv σ 0) (deriv (deriv σ) 0)) / √(Nr : ℝ) +
      2 * lam1 * δ * Ba * (2 * Bw * Cz0 * Lσ + |σ 0|) / √(N0 : ℝ) := by
  let 𝒞 := coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5
  let m : (Fin p → Fin (d + 1) → ℝ) → WeightMat p d := Matrix.of
  let Φ M := pinnNet σ A₁ a₂ (m M)
  have hof : Continuous m := continuous_pi fun q ↦
    continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply q)
  have himg : pinnNet σ A₁ a₂ '' 𝒞 = Φ '' (m ⁻¹' 𝒞) := by
    ext h; exact ⟨fun ⟨W, hW, hh⟩ ↦ ⟨Matrix.of.symm W, hW, hh⟩, fun ⟨M, hM, hh⟩ ↦ ⟨m M, hM, hh⟩⟩
  have hell := abs_huberLoss_sub_le hδ; have hell_cont := continuous_huberLoss hδ
  have hσ''_cont := continuous_of_lipschitz hLσ''
  obtain ⟨K₀, K₁, _, _, hint₁, hbd₁⟩ := exists_integrable_envelope_residualLoss hD₁ hell
    hσ hσ' hBσ hBσ' hLσ'' ν lam0 A₁ a₂ hBw
  obtain ⟨M₂, hint₂, hbd₂⟩ := exists_integrable_envelope_initialLoss hf₀_int hell hBσ lam1 A₁ a₂
  have hsym : pinnExpectedGeneralizationError Nr N0 (huberLoss δ) ν lam0 lam1 f₀ D₁ D₂
      (pinnNet σ A₁ a₂ '' 𝒞) ≤
      2 * residualRademacherComplexity Nr (huberLoss δ) ν lam0 D₁ (pinnNet σ A₁ a₂ '' 𝒞) +
        2 * initialRademacherComplexity N0 (huberLoss δ) lam1 f₀ D₂ (pinnNet σ A₁ a₂ '' 𝒞) := by
    rw [himg]; exact pinn_generalization_le_two_rademacher_of_continuous hNr hN0 (huberLoss δ) ν
      lam0 lam1 f₀ D₁ D₂ (m ⁻¹' 𝒞) Φ
      (fun xt ↦ (continuous_residualLoss_pinnNet_weight hell_cont hσ hσ' hσ''_cont ν lam0 A₁ a₂
        xt).comp hof)
      (fun x₀ ↦ (continuous_initialLoss_pinnNet_weight hell_cont hσ.continuous lam1 f₀ A₁ a₂
        x₀).comp hof)
      (fun M _ ↦ measurable_residualLoss_pinnNet hell_cont hσ hσ' hσ''_cont ν lam0 A₁ a₂ (m M))
      ⟨fun xt ↦ K₀ + K₁ * ‖toSpaceTime xt.1 xt.2‖, hint₁, fun M hM xt ↦ hbd₁ (m M) hM xt⟩
      (fun M _ ↦ measurable_initialLoss_pinnNet hell_cont hσ.continuous hf₀_meas lam1 A₁ a₂ (m M))
      ⟨M₂, hint₂, fun M _ x₀ ↦ hbd₂ (m M) x₀⟩
  have hres := residualRademacherComplexity_coordWeightClass_le hp hNr hν hlam0 hell hσ hσ'
    hLσ hLσ' hLσ'' hBσ hBσ' A₁ a₂ hBf1 hBf2 hBf3 hBf4 hBf5 hD₁ hBw
  have hinit := initialRademacherComplexity_pinnNet_le hp hN0 hlam1 hell hLσ hBσ hD₂ hf₀_meas
    hf₀_int A₁ a₂ (zero_mem_coordWeightClass A₁ a₂ hBf1 hBf2 hBf3 hBf4 hBf5) hBw hBa
  exact hsym.trans ((add_le_add (mul_le_mul_of_nonneg_left hres zero_le_two)
    (mul_le_mul_of_nonneg_left hinit zero_le_two)).trans_eq (by ring))
/-- Repaired Huber-loss PINN expected generalization error bound over `coordWeightClass`. -/
theorem pinn_generalization_bound_repaired {Nr N0 : ℕ} (hNr : 0 < Nr) (hN0 : 0 < N0) :
    pinnExpectedGeneralizationError Nr N0 (huberLoss δ) ν lam0 lam1 f₀ D₁ D₂
      (pinnNet σ A₁ a₂ '' coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5) ≤
      2 * δ * (Bw * Cz * nsRadConst1 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k)
          Bf5 Lσ Lσ' Lσ'' Bσ Bσ' +
        nsRadConst2 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k) Bf5 Bσ'
          (σ 0) (deriv σ 0) (deriv (deriv σ) 0)) / √(Nr : ℝ) +
      4 * lam1 * δ * Ba * (Bw * Cz0 * Lσ + |σ 0|) / √(N0 : ℝ) := by
  have hBa_nn : 0 ≤ Ba := (Finset.sum_nonneg fun _ _ ↦ l1NormHidden_nonneg _).trans hBa
  exact (pinn_generalization_bound_repaired_sharp hp hδ hν hlam0 hlam1 hD₁ hD₂ hf₀_meas hf₀_int
    A₁ a₂ hBf1 hBf2 hBf3 hBf4 hBf5 hBw hBa hσ hσ' hLσ hLσ' hLσ'' hBσ hBσ' hNr hN0).trans
    ((le_add_of_nonneg_right (by positivity : 0 ≤ 2 * lam1 * δ * Ba * |σ 0| / √(N0 : ℝ))).trans_eq
      (by ring))
/-- Sufficient sample sizes $N_r, N_0$ ensuring generalization error at most $\varepsilon$. -/
theorem pinn_sample_complexity_repaired {Nr N0 : ℕ} {ε : ℝ}
    (hNr : 0 < Nr) (hN0 : 0 < N0) (hε : 0 < ε)
    (hNr_ge : 16 * δ ^ 2 * (Bw * Cz * nsRadConst1 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k)
        (∑ k, Bf4 k) Bf5 Lσ Lσ' Lσ'' Bσ Bσ' + nsRadConst2 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k)
          (∑ k, Bf3 k) (∑ k, Bf4 k) Bf5 Bσ' (σ 0) (deriv σ 0) (deriv (deriv σ) 0)) ^ 2 / ε ^ 2 ≤
      (Nr : ℝ))
    (hN0_ge : 64 * lam1 ^ 2 * δ ^ 2 * Ba ^ 2 * (Bw * Cz0 * Lσ + |σ 0|) ^ 2 / ε ^ 2 ≤ (N0 : ℝ)) :
    pinnExpectedGeneralizationError Nr N0 (huberLoss δ) ν lam0 lam1 f₀ D₁ D₂
      (pinnNet σ A₁ a₂ '' coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5) ≤ ε := by
  refine (pinn_generalization_bound_repaired hp hδ hν hlam0 hlam1 hD₁ hD₂ hf₀_meas hf₀_int A₁ a₂
    hBf1 hBf2 hBf3 hBf4 hBf5 hBw hBa hσ hσ' hLσ hLσ' hLσ'' hBσ hBσ' hNr hN0).trans
    ((add_le_add (div_sqrt_le_half_of_sq_le hε hNr ?_)
      (div_sqrt_le_half_of_sq_le hε hN0 ?_)).trans_eq (add_halves ε))
  · convert hNr_ge using 1; ring
  · convert hN0_ge using 1; ring
/-- Evaluating `pinnExpectedGeneralizationError` at `minInteriorSamples` and `minInitialSamples`
guarantees expected generalization error at most $\varepsilon$. -/
theorem pinnExpectedGeneralizationError_minSamples_le {ε : ℝ} (hε : 0 < ε) :
    pinnExpectedGeneralizationError (minInteriorSamples δ Bw Cz
        (nsRadConst1 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k)
          Bf5 Lσ Lσ' Lσ'' Bσ Bσ')
        (nsRadConst2 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k) Bf5 Bσ'
          (σ 0) (deriv σ 0) (deriv (deriv σ) 0)) ε)
      (minInitialSamples lam1 δ Ba Bw Cz0 Lσ (σ 0) ε) (huberLoss δ) ν lam0 lam1 f₀ D₁ D₂
      (pinnNet σ A₁ a₂ '' coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5) ≤ ε :=
  pinn_sample_complexity_repaired hp hδ hν hlam0 hlam1 hD₁ hD₂ hf₀_meas hf₀_int A₁ a₂
    hBf1 hBf2 hBf3 hBf4 hBf5 hBw hBa hσ hσ' hLσ hLσ' hLσ'' hBσ hBσ' (minInteriorSamples_pos ..)
    (minInitialSamples_pos ..) hε (le_cast_minInteriorSamples ..) (le_cast_minInitialSamples ..)
end SmoothActivation
/-- Specialization of `pinn_generalization_bound_repaired` to $\sigma = \tanh$. -/
theorem pinn_generalization_bound_tanh {Nr N0 : ℕ} (hNr : 0 < Nr) (hN0 : 0 < N0) :
    pinnExpectedGeneralizationError Nr N0 (huberLoss δ) ν lam0 lam1 f₀ D₁ D₂
      (pinnNet Real.tanh A₁ a₂ '' coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5) ≤ 2 * δ * (Bw * Cz *
        nsRadConst1 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k) Bf5 1 1 2 1 1 +
        nsRadConst2 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k) Bf5 1 0 1 0) /
          √(Nr : ℝ) + 4 * lam1 * δ * Ba * (Bw * Cz0) / √(N0 : ℝ) := by
  simpa [Real.tanh_zero, deriv_tanh_zero, deriv_deriv_tanh_zero] using
    pinn_generalization_bound_repaired hp hδ hν hlam0 hlam1 hD₁ hD₂ hf₀_meas hf₀_int A₁ a₂
      hBf1 hBf2 hBf3 hBf4 hBf5 hBw hBa differentiable_tanh differentiable_deriv_tanh
      abs_tanh_sub_le abs_deriv_tanh_sub_le abs_deriv_deriv_tanh_sub_le
      abs_tanh_le_one abs_deriv_tanh_le_one hNr hN0
/-- Specialization of `pinn_generalization_bound_repaired` to $\sigma = \tanh^3$ (`tanhCube`). -/
theorem pinn_generalization_bound_tanhCube {Nr N0 : ℕ} (hNr : 0 < Nr) (hN0 : 0 < N0) :
    pinnExpectedGeneralizationError Nr N0 (huberLoss δ) ν lam0 lam1 f₀ D₁ D₂
      (pinnNet tanhCube A₁ a₂ '' coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5) ≤
      2 * δ * (Bw * Cz * nsRadConst1 ν lam0 (∑ k, Bf1 k) (∑ k, Bf2 k) (∑ k, Bf3 k) (∑ k, Bf4 k)
          Bf5 (3 / 4) (7 / 5) 6 1 (3 / 4)) / √(Nr : ℝ) +
      4 * lam1 * δ * Ba * (Bw * Cz0 * (3 / 4)) / √(N0 : ℝ) := by
  simpa [tanhCube_zero, deriv_tanhCube_zero, deriv_deriv_tanhCube_zero, nsRadConst2_zero_origin]
    using pinn_generalization_bound_repaired hp hδ hν hlam0 hlam1 hD₁ hD₂ hf₀_meas hf₀_int A₁ a₂
      hBf1 hBf2 hBf3 hBf4 hBf5 hBw hBa differentiable_tanhCube differentiable_deriv_tanhCube
      abs_tanhCube_sub_le abs_deriv_tanhCube_sub_le abs_deriv_deriv_tanhCube_sub_le
      abs_tanhCube_le_one abs_deriv_tanhCube_le hNr hN0
end GeneralPINN

section DimOneHuberPINN
variable {p Nr N0 : ℕ} (hp : 0 < p) (hNr : 0 < Nr) (hN0 : 0 < N0) {δ ν lam0 lam1 : ℝ}
  (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (hlam0 : 0 ≤ lam0) (hlam1 : 0 ≤ lam1)
  {σ : ℝ → ℝ} {Lσ Lσ' Lσ'' Bσ Bσ' : ℝ} (hσ : Differentiable ℝ σ) (hσ' : Differentiable ℝ (deriv σ))
  (hLσ : ∀ x y, |σ x - σ y| ≤ Lσ * |x - y|) (hLσ' : ∀ x y, |deriv σ x - deriv σ y| ≤ Lσ' * |x - y|)
  (hLσ'' : ∀ x y, |deriv (deriv σ) x - deriv (deriv σ) y| ≤ Lσ'' * |x - y|)
  (hBσ : ∀ x, |σ x| ≤ Bσ) (hBσ' : ∀ x, |deriv σ x| ≤ Bσ') {D₁ : Measure (SpacePoint 1 × ℝ)}
  [IsProbabilityMeasure D₁] {D₂ : Measure (SpacePoint 1)} [IsProbabilityMeasure D₂] {Cz Cz0 : ℝ}
  (hD₁ : HasInteriorMomentBound D₁ Cz) (hD₂ : HasInitialMomentBound D₂ Cz0)
  {f₀ : SpacePoint 1 → SpacePoint 1} (hf₀_meas : Measurable f₀) (hf₀_int : Integrable f₀ D₂)
  (A₁ : Matrix (Fin 1) (Fin p) ℝ) (a₂ : HiddenVec p) {Bf1 Bf2 Bf3 Bf4 Bf5 Bw Ba : ℝ}
  (hBf1 : 0 ≤ Bf1) (hBf2 : 0 ≤ Bf2) (hBf3 : 0 ≤ Bf3) (hBf4 : 0 ≤ Bf4) (hBf5 : 0 ≤ Bf5)
  (hBw : ∀ W ∈ weightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5, ∀ q, ‖rowVec W q‖ ≤ Bw)
  (hBa : l1NormHidden (velRowSum A₁) ≤ Ba)
include hp hNr hN0 hδ hν hlam0 hlam1 hσ hσ' hLσ hLσ' hLσ'' hBσ hBσ' hD₁ hD₂ hf₀_meas hf₀_int
  hBf1 hBf2 hBf3 hBf4 hBf5 hBw hBa
/-- Verbatim $d = 1$ generalization bound on `weightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5`. -/
theorem pinn_generalization_bound_dim_one :
    pinnExpectedGeneralizationError Nr N0 (huberLoss δ) ν lam0 lam1 f₀ D₁ D₂
      (pinnNet σ A₁ a₂ '' weightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5) ≤
      2 * δ * (Bw * Cz * nsRadConst1 ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Lσ Lσ' Lσ'' Bσ Bσ' +
        nsRadConst2 ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Bσ' (σ 0) (deriv σ 0) (deriv (deriv σ) 0)) /
          √(Nr : ℝ) + 4 * lam1 * δ * Ba * (Bw * Cz0 * Lσ + |σ 0|) / √(N0 : ℝ) := by
  have hcls := coordWeightClass_eq_weightClass_of_dim_one A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5
  have hBa' : (∑ k, l1NormHidden (velRow A₁ k)) ≤ Ba := by
    simpa [Fin.sum_univ_one, show velRowSum A₁ = velRow A₁ 0 by ext; simp] using hBa
  rw [← hcls]; exact (pinn_generalization_bound_repaired hp hδ hν hlam0 hlam1 hD₁ hD₂ hf₀_meas
    hf₀_int A₁ a₂ (fun _ ↦ hBf1) (fun _ ↦ hBf2) (fun _ ↦ hBf3) (fun _ ↦ hBf4) hBf5
    (by rwa [hcls]) hBa' hσ hσ' hLσ hLσ' hLσ'' hBσ hBσ' hNr hN0).trans_eq (by simp)
/-- One-dimensional sample-complexity sufficiency on `weightClass`. -/
theorem pinn_sample_complexity_dim_one {ε : ℝ} (hε : 0 < ε)
    (hNr_ge : 16 * δ ^ 2 * (Bw * Cz * nsRadConst1 ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Lσ Lσ' Lσ'' Bσ Bσ' +
      nsRadConst2 ν lam0 Bf1 Bf2 Bf3 Bf4 Bf5 Bσ' (σ 0) (deriv σ 0) (deriv (deriv σ) 0)) ^ 2 /
        ε ^ 2 ≤ (Nr : ℝ))
    (hN0_ge : 64 * lam1 ^ 2 * δ ^ 2 * Ba ^ 2 * (Bw * Cz0 * Lσ + |σ 0|) ^ 2 / ε ^ 2 ≤ (N0 : ℝ)) :
    pinnExpectedGeneralizationError Nr N0 (huberLoss δ) ν lam0 lam1 f₀ D₁ D₂
      (pinnNet σ A₁ a₂ '' weightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5) ≤ ε := by
  have hcls := coordWeightClass_eq_weightClass_of_dim_one A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5
  have hBa' : (∑ k, l1NormHidden (velRow A₁ k)) ≤ Ba := by
    simpa [Fin.sum_univ_one, show velRowSum A₁ = velRow A₁ 0 by ext; simp] using hBa
  rw [← hcls]; exact pinn_sample_complexity_repaired hp hδ hν hlam0 hlam1 hD₁ hD₂ hf₀_meas hf₀_int
    A₁ a₂ (fun _ ↦ hBf1) (fun _ ↦ hBf2) (fun _ ↦ hBf3) (fun _ ↦ hBf4) hBf5 (by rwa [hcls]) hBa'
    hσ hσ' hLσ hLσ' hLσ'' hBσ hBσ' hNr hN0 hε (by simpa only [Fin.sum_univ_one] using hNr_ge) hN0_ge
end DimOneHuberPINN

/-! ### 5. Asymptotic Sample Complexity and Collocation Sample Ratios -/

private lemma cast_max_one_ceil_le_add_one {x : ℝ} (hx : 0 ≤ x) :
    ((max 1 ⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := by
  rcases Nat.eq_zero_or_pos ⌈x⌉₊ with h0 | hpos; · rw [h0]; norm_num; exact hx
  rw [max_eq_right (Nat.succ_le_of_lt hpos)]; exact (Nat.ceil_lt_add_one hx).le
private lemma max_one_ceil_div_sq_le {K ε : ℝ} (hε : 0 < ε) (hle : ε ≤ K) :
    ((max 1 ⌈K ^ 2 / ε ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * K ^ 2 / ε ^ 2 := by
  have hx1 : 1 ≤ K ^ 2 / ε ^ 2 :=
    (one_le_div (sq_pos_of_pos hε)).mpr (pow_le_pow_left₀ hε.le hle 2)
  exact (by linarith [cast_max_one_ceil_le_add_one (zero_le_one.trans hx1)] :
    _ ≤ K ^ 2 / ε ^ 2 + K ^ 2 / ε ^ 2).trans_eq (by ring)
private lemma eventually_Ioo_nhdsGT {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ ε ≤ r :=
  eventually_nhdsWithin_iff.mpr (mem_of_superset (Iio_mem_nhds hr) fun _ hlt hgt ↦ ⟨hgt, hlt.le⟩)
private lemma isBigO_max_one_ceil_div_sq {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    (fun ε : ℝ ↦ ((max 1 ⌈c ^ 2 * K ^ 2 / ε ^ 2⌉₊ : ℕ) : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ K ^ 2 / ε ^ 2) := by
  refine IsBigO.of_bound (2 * c ^ 2) ?_
  filter_upwards [eventually_Ioo_nhdsGT (mul_pos hc hK)] with ε ⟨hε_pos, hε_le⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), ← mul_pow]
  exact (max_one_ceil_div_sq_le hε_pos hε_le).trans_eq (by ring)
private lemma den_initial_pos {lam1 δ Ba Bw Cz0 Lσ c0 ε : ℝ}
    (hK0 : 0 < lam1 * δ * Ba * (Bw * Cz0 * Lσ + |c0|)) (hε2 : 0 < ε ^ 2) :
    0 < 64 * lam1 ^ 2 * δ ^ 2 * Ba ^ 2 * (Bw * Cz0 * Lσ + |c0|) ^ 2 / ε ^ 2 := by
  have := sq_pos_of_pos hK0; rw [show 64 * lam1 ^ 2 * δ ^ 2 * Ba ^ 2 * (Bw * Cz0 * Lσ + |c0|) ^ 2 =
    64 * (lam1 * δ * Ba * (Bw * Cz0 * Lσ + |c0|)) ^ 2 by ring]; positivity
/-- Asymptotic interior sample complexity $N_r(\varepsilon) = \mathcal{O}(\varepsilon^{-2})$. -/
theorem isBigO_minInteriorSamples {δ Bw Cz C₁ C₂ : ℝ} (hKr : 0 < δ * (Bw * Cz * C₁ + C₂)) :
    (fun ε : ℝ ↦ (minInteriorSamples δ Bw Cz C₁ C₂ ε : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ δ ^ 2 * (Bw * Cz * C₁ + C₂) ^ 2 / ε ^ 2) := by
  simpa only [minInteriorSamples_def, mul_pow, mul_assoc, show (4 : ℝ) ^ 2 = 16 by norm_num] using
    isBigO_max_one_ceil_div_sq (c := 4) (by norm_num) hKr
/-- Asymptotic initial sample complexity $N_0(\varepsilon) = \mathcal{O}(\varepsilon^{-2})$. -/
theorem isBigO_minInitialSamples {lam1 δ Ba Bw Cz0 Lσ c0 : ℝ}
    (hK0 : 0 < lam1 * δ * Ba * (Bw * Cz0 * Lσ + |c0|)) :
    (fun ε : ℝ ↦ (minInitialSamples lam1 δ Ba Bw Cz0 Lσ c0 ε : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ lam1 ^ 2 * δ ^ 2 * Ba ^ 2 * (Bw * Cz0 * Lσ + |c0|) ^ 2 / ε ^ 2) := by
  simpa only [minInitialSamples_def, mul_pow, mul_assoc, show (8 : ℝ) ^ 2 = 64 by norm_num] using
    isBigO_max_one_ceil_div_sq (c := 8) (by norm_num) hK0
/-- Non-asymptotic collocation sample ratio bound for $0 < \varepsilon \le 1$. -/
theorem minSampleRatio_le_of_le_one (δ Bw Cz C₁ C₂ : ℝ) {lam1 Ba Cz0 Lσ c0 ε : ℝ}
    (hK0 : 0 < lam1 * δ * Ba * (Bw * Cz0 * Lσ + |c0|)) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    (minInteriorSamples δ Bw Cz C₁ C₂ ε : ℝ) / (minInitialSamples lam1 δ Ba Bw Cz0 Lσ c0 ε : ℝ) ≤
      (1 + 16 * δ ^ 2 * (Bw * Cz * C₁ + C₂) ^ 2) /
        (64 * lam1 ^ 2 * δ ^ 2 * Ba ^ 2 * (Bw * Cz0 * Lσ + |c0|) ^ 2) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hnum : (minInteriorSamples δ Bw Cz C₁ C₂ ε : ℝ) ≤
      (1 + 16 * δ ^ 2 * (Bw * Cz * C₁ + C₂) ^ 2) / ε ^ 2 := by
    rw [minInteriorSamples_def, add_div]
    have h1 : 1 ≤ 1 / ε ^ 2 := (one_le_div hε2_pos).mpr (by nlinarith)
    linarith [cast_max_one_ceil_le_add_one
      (show 0 ≤ 16 * δ ^ 2 * (Bw * Cz * C₁ + C₂) ^ 2 / ε ^ 2 by positivity)]
  exact (div_le_div₀ (by positivity) hnum (den_initial_pos hK0 hε2_pos)
    (le_cast_minInitialSamples ..)).trans_eq (by have := hε2_pos.ne'; field_simp)
/-- Sharp $\delta$-independent sample ratio bound for
$0 < \varepsilon \le 4 \delta (B_{\bm{w}} C_{\bm{z}} C_1 + C_2)$. -/
theorem minSampleRatio_le {δ Bw Cz C₁ C₂ lam1 Ba Cz0 Lσ c0 ε : ℝ}
    (hK0 : 0 < lam1 * δ * Ba * (Bw * Cz0 * Lσ + |c0|))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 4 * (δ * (Bw * Cz * C₁ + C₂))) :
    (minInteriorSamples δ Bw Cz C₁ C₂ ε : ℝ) / (minInitialSamples lam1 δ Ba Bw Cz0 Lσ c0 ε : ℝ) ≤
      (1 / 2 : ℝ) *
        ((Bw * Cz * C₁ + C₂) ^ 2 / (lam1 ^ 2 * Ba ^ 2 * (Bw * Cz0 * Lσ + |c0|) ^ 2)) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hnum : (minInteriorSamples δ Bw Cz C₁ C₂ ε : ℝ) ≤
      32 * δ ^ 2 * (Bw * Cz * C₁ + C₂) ^ 2 / ε ^ 2 := by
    simpa only [minInteriorSamples_def, mul_pow, ← mul_assoc, show (4 : ℝ) ^ 2 = 16 by norm_num,
      show (2 : ℝ) * 16 = 32 by norm_num] using max_one_ceil_div_sq_le hε_pos hε_le
  refine (div_le_div₀ (by positivity) hnum (den_initial_pos hK0 hε2_pos)
    (le_cast_minInitialSamples ..)).trans_eq ?_
  have hne := hK0.ne'; simp only [mul_ne_zero_iff] at hne
  rcases hne with ⟨⟨⟨_, _⟩, _⟩, _⟩; have := hε_pos.ne'; field_simp; ring
/-- Boundedness $N_r(\varepsilon) / N_0(\varepsilon) = \mathcal{O}(1)$ as $\varepsilon \to 0^+$. -/
theorem isBigO_minSampleRatio (δ Bw Cz C₁ C₂ : ℝ) {lam1 Ba Cz0 Lσ c0 : ℝ}
    (hK0 : 0 < lam1 * δ * Ba * (Bw * Cz0 * Lσ + |c0|)) :
    (fun ε : ℝ ↦ (minInteriorSamples δ Bw Cz C₁ C₂ ε : ℝ) /
      (minInitialSamples lam1 δ Ba Bw Cz0 Lσ c0 ε : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound ((1 + 16 * δ ^ 2 * (Bw * Cz * C₁ + C₂) ^ 2) /
      (64 * lam1 ^ 2 * δ ^ 2 * Ba ^ 2 * (Bw * Cz0 * Lσ + |c0|) ^ 2)) ?_
  filter_upwards [eventually_Ioo_nhdsGT zero_lt_one] with ε ⟨hε_pos, hε_le⟩
  rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one]
  exact minSampleRatio_le_of_le_one δ Bw Cz C₁ C₂ hK0 hε_pos hε_le

end Papers.arxiv_2603_23072
