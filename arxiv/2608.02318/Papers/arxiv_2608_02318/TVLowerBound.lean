module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poojan Shah, "Noisy k-means++ is Not too
   Noisy", arXiv:2608.02318, https://arxiv.org/abs/2608.02318. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Papers.arxiv_2608_02318.Defs

/-!
# Total Variation Closeness Gives No Guarantee (Section 5.2)

Formalization of Section 5.2 of Poojan Shah, *"Noisy $k$-means++ is Not too Noisy"*
(`arXiv:2608.02318`): Theorem `thm:tv-no-guarantee` (`main.tex:1217-1282`) and
Corollary `cor:vanishing-tv` (`main.tex:1284-1302`).

## Main definitions

- `tvPoint`, `tvDataset`: the four-point Euclidean $2$-means instance
  $A = \{a_1, a_2\}$, $B = \{b_1, b_2\} \subset \mathbb{R}^3$ (`main.tex:1229-1242`).
- `tvExactD2Step`: exact second-round $D^2$-sampling distribution $p_{C_1}$ on a dataset $X$.
- `tvPerturbedStep`: symmetric support-preserving round-2 sampling rule at total variation
  distance $\eta$ from exact $D^2$-sampling (`main.tex:1257-1269`).
- `twoRoundExpectedCost`: expected final $2$-means cost $\mathbf{E}[\varphi(X, \{Y_1, Y_2\})]$.

## Main results

- `tvDataset_optCost_eq`: $\mathrm{OPT}_2(X_{\delta, \Delta}) = \delta^2$ for
  $\Delta^2 \ge 2\delta^2$ (`main.tex:1243-1247`).
- `tv_no_guarantee`: **Theorem 5.6 (`thm:tv-no-guarantee`, `main.tex:1217-1226`)** — for every
  $0 < \eta < 1$ and $M \in \mathbb{R}$, there is a Euclidean $2$-means instance and a
  support-preserving sampling rule at TV distance $\eta$ from exact $D^2$-sampling whose
  expected approximation ratio exceeds $M$.
- `vanishing_tv_unbounded_ratio`: **Corollary 5.7 (`cor:vanishing-tv`, `main.tex:1284-1295`)** —
  there is a sequence of $2$-means instances and support-preserving sampling rules whose TV
  distance tends to $0$ while the expected approximation ratio diverges to $+\infty$.
-/

public section

namespace Papers.arxiv_2608_02318

open Filter Topology
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-- Partner involution on `Fin 4`: swaps `0 ↔ 1` ($a_1 \leftrightarrow a_2$) and
`2 ↔ 3` ($b_1 \leftrightarrow b_2$). -/
def tvPartner : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩

/-- The four points $a_1, a_2, b_1, b_2 \in \mathbb{R}^3$ of the TV lower-bound instance
(`main.tex:1235-1242`), with $L = \sqrt{\Delta^2 - \delta^2 / 2}$. -/
noncomputable def tvPoint (δ Δ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩ => WithLp.toLp 2 ![-(δ / 2), 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![δ / 2, 0, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, -(δ / 2), Real.sqrt (Δ ^ 2 - δ ^ 2 / 2)]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, δ / 2, Real.sqrt (Δ ^ 2 - δ ^ 2 / 2)]

/-- The four-point Euclidean $2$-means instance $X_{\delta, \Delta} = \{a_1, a_2, b_1, b_2\}
\subset \mathbb{R}^3$ (`main.tex:1229-1242`). -/
noncomputable def tvDataset (δ Δ : ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Finset.univ.image (tvPoint δ Δ)

/-- Exact second-round $D^2$-sampling distribution on a finite dataset $X$ (with $|X| \ge 2$)
given first center `x₁ : X`. -/
noncomputable def tvExactD2Step {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hcard : 2 ≤ X.card) (x₁ : X) : PMF X := by
  classical
  refine PMF.ofFintype (fun x₂ : X ↦ ENNReal.ofReal (d2Prob X {x₁.1} x₂.1)) ?_
  have hpos : 0 < kmeansCost X {x₁.1} :=
    kmeansCost_pos_of_card_lt (Finset.singleton_nonempty _) (by rw [Finset.card_singleton]; omega)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x₂ _ ↦ d2Prob_nonneg X {x₁.1} x₂.1)]
  have hsum : ∑ x₂ : X, d2Prob X {x₁.1} x₂.1 = 1 := by
    rw [Finset.sum_coe_sort X (fun x ↦ d2Prob X {x₁.1} x)]
    exact sum_d2Prob hpos
  rw [hsum, ENNReal.ofReal_one]

/-- Expected final $2$-means cost $\mathbf{E}[\varphi(X, \{Y_1, Y_2\})]$ when $Y_1 \sim q_1$ and
$Y_2 \sim q_2(Y_1)$. -/
noncomputable def twoRoundExpectedCost {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (qFirst : PMF X) (qStep : X → PMF X) : ℝ :=
  ∑ x₁ : X, (qFirst x₁).toReal * ∑ x₂ : X, (qStep x₁ x₂).toReal * kmeansCost X {x₁.1, x₂.1}

/-- Explicit squared distance between any two points of `tvPoint δ Δ`. -/
theorem tvPoint_norm_sq {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ) (i j : Fin 4) :
    ‖tvPoint δ Δ i - tvPoint δ Δ j‖ ^ 2 =
      if i = j then 0 else if j = tvPartner i then δ ^ 2 else Δ ^ 2 := by
  have hL : 0 ≤ Δ ^ 2 - δ ^ 2 / 2 := by nlinarith
  have hLsq : Real.sqrt (Δ ^ 2 - δ ^ 2 / 2) ^ 2 = Δ ^ 2 - δ ^ 2 / 2 := Real.sq_sqrt hL
  fin_cases i <;> fin_cases j <;>
    simp [tvPoint, tvPartner, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] <;>
    nlinarith [hLsq]

theorem tvPoint_injective {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ) :
    Function.Injective (tvPoint δ Δ) := by
  intro i j hij
  by_contra hne
  have h0 : ‖tvPoint δ Δ i - tvPoint δ Δ j‖ ^ 2 = 0 := by
    rw [hij, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [tvPoint_norm_sq hδ hΔ i j] at h0
  simp only [hne, ↓reduceIte] at h0
  split_ifs at h0 <;> nlinarith

theorem tvDataset_card {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ) :
    (tvDataset δ Δ).card = 4 := by
  unfold tvDataset
  rw [Finset.card_image_of_injective _ (tvPoint_injective hδ hΔ)]
  simp

theorem tvPoint_mem_tvDataset (δ Δ : ℝ) (i : Fin 4) :
    tvPoint δ Δ i ∈ tvDataset δ Δ :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- Equiv identifying `Fin 4` with the subtype `tvDataset δ Δ`. -/
noncomputable def tvPointEquiv {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ) :
    Fin 4 ≃ tvDataset δ Δ :=
  Equiv.ofBijective (fun i ↦ ⟨tvPoint δ Δ i, tvPoint_mem_tvDataset δ Δ i⟩)
    ⟨fun _ _ h ↦ tvPoint_injective hδ hΔ (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, rfl⟩⟩

private theorem sq_norm_sub_add_ge_half {d : ℕ} (x y c : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ ^ 2 / 2 ≤ ‖x - c‖ ^ 2 + ‖y - c‖ ^ 2 := by
  have htri : ‖x - y‖ ≤ ‖x - c‖ + ‖y - c‖ := by
    have heq : x - y = (x - c) - (y - c) := by abel
    rw [heq]
    exact norm_sub_le (x - c) (y - c)
  have hsq : ‖x - y‖ ^ 2 ≤ (‖x - c‖ + ‖y - c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖x - c‖ - ‖y - c‖)]

private theorem tvPartner_ne_self (i : Fin 4) : tvPartner i ≠ i := by
  fin_cases i <;> decide

/-- Exact optimal $2$-means cost $\mathrm{OPT}_2(X_{\delta, \Delta}) = \delta^2$ whenever
$0 < \delta$, $0 < \Delta$, and $2 \delta^2 \le \Delta^2$ (`main.tex:1243-1247`). -/
theorem tvDataset_optCost_eq {δ Δ : ℝ} (hδ : 0 < δ) (hΔ0 : 0 < Δ) (hΔ2 : 2 * δ ^ 2 ≤ Δ ^ 2) :
    optCost (tvDataset δ Δ) 2 = δ ^ 2 := by
  classical
  have hΔ : δ < Δ := by nlinarith
  have hL_pos : 0 < Real.sqrt (Δ ^ 2 - δ ^ 2 / 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hle : optCost (tvDataset δ Δ) 2 ≤ δ ^ 2 := by
    let cA : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    let cB : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, Real.sqrt (Δ ^ 2 - δ ^ 2 / 2)]
    have hcne : cA ≠ cB := by
      intro h
      have h2 := congrFun (congrArg WithLp.ofLp h) (2 : Fin 3)
      simp only [cA, cB, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
      linarith
    have hcard : ({cA, cB} : Finset (EuclideanSpace ℝ (Fin 3))).card = 2 :=
      Finset.card_pair hcne
    refine le_trans (optCost_le_of_card_eq hcard) ?_
    rw [kmeansCost_eq_sum, tvDataset, Finset.sum_image (fun a _ b _ h ↦ tvPoint_injective hδ hΔ h),
      Fin.sum_univ_four]
    have h0 : pointCost (tvPoint δ Δ 0) {cA, cB} ≤ δ ^ 2 / 4 := by
      refine le_trans (pointCost_le _ (Finset.mem_insert_self cA {cB})) ?_
      simp [tvPoint, cA, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      ring_nf; exact le_rfl
    have h1 : pointCost (tvPoint δ Δ 1) {cA, cB} ≤ δ ^ 2 / 4 := by
      refine le_trans (pointCost_le _ (Finset.mem_insert_self cA {cB})) ?_
      simp [tvPoint, cA, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      ring_nf; exact le_rfl
    have h2 : pointCost (tvPoint δ Δ 2) {cA, cB} ≤ δ ^ 2 / 4 := by
      refine le_trans (pointCost_le _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self cB))) ?_
      simp [tvPoint, cB, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      ring_nf; exact le_rfl
    have h3 : pointCost (tvPoint δ Δ 3) {cA, cB} ≤ δ ^ 2 / 4 := by
      refine le_trans (pointCost_le _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self cB))) ?_
      simp [tvPoint, cB, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      ring_nf; exact le_rfl
    linarith
  have hge : δ ^ 2 ≤ optCost (tvDataset δ Δ) 2 := by
    apply le_optCost_of_forall_card_eq (by rw [tvDataset_card hδ hΔ]; omega)
    intro C hCcard
    obtain ⟨c₁, c₂, _, rfl⟩ := Finset.card_eq_two.mp hCcard
    have hCne : ({c₁, c₂} : Finset (EuclideanSpace ℝ (Fin 3))).Nonempty :=
      Finset.insert_nonempty c₁ {c₂}
    have hpick : ∀ i : Fin 4, ∃ c ∈ ({c₁, c₂} : Finset _),
        pointCost (tvPoint δ Δ i) {c₁, c₂} = ‖tvPoint δ Δ i - c‖ ^ 2 := fun i ↦
      exists_mem_pointCost_eq _ hCne
    choose f hf_mem hf_eq using hpick
    have hcost : kmeansCost (tvDataset δ Δ) {c₁, c₂} =
        ‖tvPoint δ Δ 0 - f 0‖ ^ 2 + ‖tvPoint δ Δ 1 - f 1‖ ^ 2 +
          ‖tvPoint δ Δ 2 - f 2‖ ^ 2 + ‖tvPoint δ Δ 3 - f 3‖ ^ 2 := by
      rw [kmeansCost_eq_sum, tvDataset,
        Finset.sum_image (fun a _ b _ h ↦ tvPoint_injective hδ hΔ h), Fin.sum_univ_four]
      simp_rw [hf_eq]
    rw [hcost]
    by_cases h01 : f 0 = f 1
    · by_cases h23 : f 2 = f 3
      · have ha := sq_norm_sub_add_ge_half (tvPoint δ Δ 0) (tvPoint δ Δ 1) (f 0)
        have hb := sq_norm_sub_add_ge_half (tvPoint δ Δ 2) (tvPoint δ Δ 3) (f 2)
        rw [tvPoint_norm_sq hδ hΔ 0 1] at ha
        rw [tvPoint_norm_sq hδ hΔ 2 3] at hb
        simp [tvPartner] at ha hb
        rw [← h01, ← h23]
        linarith
      · have hf0_in : f 0 = f 2 ∨ f 0 = f 3 := by
          have h0 := Finset.mem_insert.mp (hf_mem 0)
          have h2 := Finset.mem_insert.mp (hf_mem 2)
          have h3 := Finset.mem_insert.mp (hf_mem 3)
          simp only [Finset.mem_singleton] at h0 h2 h3
          rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
            first | exact Or.inl (h0.trans h2.symm) | exact Or.inr (h0.trans h3.symm) |
              exact absurd (h2.trans h3.symm) h23
        rcases hf0_in with h02 | h03
        · have hab := sq_norm_sub_add_ge_half (tvPoint δ Δ 0) (tvPoint δ Δ 2) (f 0)
          rw [tvPoint_norm_sq hδ hΔ 0 2] at hab
          simp [tvPartner] at hab
          rw [← h02]
          nlinarith [sq_nonneg ‖tvPoint δ Δ 1 - f 1‖, sq_nonneg ‖tvPoint δ Δ 3 - f 3‖]
        · have hab := sq_norm_sub_add_ge_half (tvPoint δ Δ 0) (tvPoint δ Δ 3) (f 0)
          rw [tvPoint_norm_sq hδ hΔ 0 3] at hab
          simp [tvPartner] at hab
          rw [← h03]
          nlinarith [sq_nonneg ‖tvPoint δ Δ 1 - f 1‖, sq_nonneg ‖tvPoint δ Δ 2 - f 2‖]
    · have hf2_in : f 2 = f 0 ∨ f 2 = f 1 := by
        have h0 := Finset.mem_insert.mp (hf_mem 0)
        have h1 := Finset.mem_insert.mp (hf_mem 1)
        have h2 := Finset.mem_insert.mp (hf_mem 2)
        simp only [Finset.mem_singleton] at h0 h1 h2
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          first | exact Or.inl (h2.trans h0.symm) | exact Or.inr (h2.trans h1.symm) |
            exact absurd (h0.trans h1.symm) h01
      rcases hf2_in with h20 | h21
      · have hab := sq_norm_sub_add_ge_half (tvPoint δ Δ 0) (tvPoint δ Δ 2) (f 0)
        rw [tvPoint_norm_sq hδ hΔ 0 2] at hab
        simp [tvPartner] at hab
        rw [h20]
        nlinarith [sq_nonneg ‖tvPoint δ Δ 1 - f 1‖, sq_nonneg ‖tvPoint δ Δ 3 - f 3‖]
      · have hab := sq_norm_sub_add_ge_half (tvPoint δ Δ 1) (tvPoint δ Δ 2) (f 1)
        rw [tvPoint_norm_sq hδ hΔ 1 2] at hab
        simp [tvPartner] at hab
        rw [h21]
        nlinarith [sq_nonneg ‖tvPoint δ Δ 0 - f 0‖, sq_nonneg ‖tvPoint δ Δ 3 - f 3‖]
  exact le_antisymm hle hge

/-- Exact second-round $D^2$-sampling probability values on `tvDataset δ Δ`. -/
private theorem tvExactD2Step_apply {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ) (i j : Fin 4) :
    (tvExactD2Step (tvDataset δ Δ) (by rw [tvDataset_card hδ hΔ]; omega)
      (tvPointEquiv hδ hΔ i) (tvPointEquiv hδ hΔ j)).toReal =
      if j = i then 0
      else if j = tvPartner i then δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2)
      else Δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) := by
  have htot : kmeansCost (tvDataset δ Δ) {tvPoint δ Δ i} = δ ^ 2 + 2 * Δ ^ 2 := by
    rw [kmeansCost_eq_sum, tvDataset, Finset.sum_image (fun a _ b _ h ↦ tvPoint_injective hδ hΔ h),
      Fin.sum_univ_four]
    simp only [pointCost_singleton]
    have h0 := tvPoint_norm_sq hδ hΔ 0 i
    have h1 := tvPoint_norm_sq hδ hΔ 1 i
    have h2 := tvPoint_norm_sq hδ hΔ 2 i
    have h3 := tvPoint_norm_sq hδ hΔ 3 i
    fin_cases i <;> simp [tvPartner] at h0 h1 h2 h3 ⊢ <;> linarith
  have heq_e : ∀ r : Fin 4, (tvPointEquiv hδ hΔ r).1 = tvPoint δ Δ r := fun _ ↦ rfl
  unfold tvExactD2Step
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (d2Prob_nonneg _ _ _), heq_e, heq_e,
    d2Prob_of_mem (tvPoint_mem_tvDataset δ Δ j), pointCost_singleton, htot,
    tvPoint_norm_sq hδ hΔ j i]
  fin_cases i <;> fin_cases j <;> simp [tvPartner]

/-- Symmetric support-preserving round-2 sampling rule at total variation distance $\eta$ from
exact $D^2$-sampling on `tvDataset δ Δ` (`main.tex:1257-1269`). -/
noncomputable def tvPerturbedStep {δ Δ η : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ)
    (hη0 : 0 < η) (hη_lt : η < 1 - δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2))
    (x₁ : tvDataset δ Δ) : PMF (tvDataset δ Δ) := by
  let t : ℝ := δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2)
  let prob : Fin 4 → Fin 4 → ℝ := fun i j ↦
    if j = i then 0 else if j = tvPartner i then t + η else (1 - t - η) / 2
  have hnn : ∀ i j : Fin 4, 0 ≤ prob i j := fun i j ↦ by
    unfold prob
    split_ifs
    · exact le_rfl
    · have ht0 : 0 ≤ t := by positivity
      linarith
    · linarith
  have hsum_fin : ∀ i : Fin 4, ∑ j : Fin 4, prob i j = 1 := fun i ↦ by
    rw [Fin.sum_univ_four]
    fin_cases i <;> simp [prob, tvPartner] <;> ring
  refine PMF.ofFintype (fun x₂ : tvDataset δ Δ ↦
    ENNReal.ofReal (prob ((tvPointEquiv hδ hΔ).symm x₁) ((tvPointEquiv hδ hΔ).symm x₂))) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x₂ _ ↦ hnn _ _)]
  have hsum : ∑ x₂ : tvDataset δ Δ,
      prob ((tvPointEquiv hδ hΔ).symm x₁) ((tvPointEquiv hδ hΔ).symm x₂) = 1 := by
    rw [Equiv.sum_comp (tvPointEquiv hδ hΔ).symm (prob ((tvPointEquiv hδ hΔ).symm x₁))]
    exact hsum_fin _
  rw [hsum, ENNReal.ofReal_one]

/-- The perturbed rule `tvPerturbedStep` has the exact same support as exact $D^2$-sampling. -/
theorem tvPerturbedStep_support_eq {δ Δ η : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ)
    (hη0 : 0 < η) (hη_lt : η < 1 - δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2))
    (x₁ : tvDataset δ Δ) :
    (tvPerturbedStep hδ hΔ hη0 hη_lt x₁).support =
      (tvExactD2Step (tvDataset δ Δ) (by rw [tvDataset_card hδ hΔ]; omega) x₁).support := by
  have hΔ_pos : 0 < Δ := lt_trans hδ hΔ
  have hden : 0 < δ ^ 2 + 2 * Δ ^ 2 := by positivity
  ext x₂
  set i := (tvPointEquiv hδ hΔ).symm x₁
  set j := (tvPointEquiv hδ hΔ).symm x₂
  have hx₁ : x₁ = tvPointEquiv hδ hΔ i := ((tvPointEquiv hδ hΔ).apply_symm_apply x₁).symm
  have hx₂ : x₂ = tvPointEquiv hδ hΔ j := ((tvPointEquiv hδ hΔ).apply_symm_apply x₂).symm
  rw [PMF.mem_support_iff, PMF.mem_support_iff, hx₁, hx₂]
  have hq : tvPerturbedStep hδ hΔ hη0 hη_lt (tvPointEquiv hδ hΔ i) (tvPointEquiv hδ hΔ j) =
      ENNReal.ofReal (if j = i then 0
        else if j = tvPartner i then δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) + η
        else (1 - δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) - η) / 2) := by
    simp [tvPerturbedStep]
  have hp_real := tvExactD2Step_apply hδ hΔ i j
  have hp_iff : tvExactD2Step (tvDataset δ Δ) (by rw [tvDataset_card hδ hΔ]; omega)
      (tvPointEquiv hδ hΔ i) (tvPointEquiv hδ hΔ j) ≠ 0 ↔
      (tvExactD2Step (tvDataset δ Δ) (by rw [tvDataset_card hδ hΔ]; omega)
        (tvPointEquiv hδ hΔ i) (tvPointEquiv hδ hΔ j)).toReal ≠ 0 := by
    constructor
    · intro hne
      exact ENNReal.toReal_ne_zero.mpr ⟨hne, PMF.apply_ne_top _ _⟩
    · intro hne h0
      exact hne (by simp [h0])
  rw [hq, hp_iff, hp_real]
  by_cases hji : j = i
  · simp [hji]
  · by_cases hjp : j = tvPartner i
    · have h1 : 0 < δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) + η := by positivity
      have h2 : δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) ≠ 0 := ne_of_gt (by positivity)
      simp only [hjp, tvPartner_ne_self i, ↓reduceIte, ne_eq, ENNReal.ofReal_eq_zero,
        not_le.mpr h1, h2]
    · have h1 : 0 < (1 - δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) - η) / 2 := by linarith
      have h2 : Δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) ≠ 0 := ne_of_gt (by positivity)
      simp only [hji, hjp, ↓reduceIte, ne_eq, ENNReal.ofReal_eq_zero, not_le.mpr h1, h2]

/-- The total variation distance between `tvPerturbedStep` and exact $D^2$-sampling is
identically $\eta$ (`main.tex:1264-1269`). -/
theorem tvPerturbedStep_dist_eq {δ Δ η : ℝ} (hδ : 0 < δ) (hΔ : δ < Δ)
    (hη0 : 0 < η) (hη_lt : η < 1 - δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2))
    (x₁ : tvDataset δ Δ) :
    dist (tvPerturbedStep hδ hΔ hη0 hη_lt x₁)
      (tvExactD2Step (tvDataset δ Δ) (by rw [tvDataset_card hδ hΔ]; omega) x₁) = η := by
  have hden : 0 < δ ^ 2 + 2 * Δ ^ 2 := by positivity
  have ht_sub : (1 - δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2)) / 2 = Δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) := by
    field_simp [ne_of_gt hden]
    ring
  rw [Cslib.Probability.PMF.dist_eq]
  set i := (tvPointEquiv hδ hΔ).symm x₁
  have hx₁ : x₁ = tvPointEquiv hδ hΔ i := ((tvPointEquiv hδ hΔ).apply_symm_apply x₁).symm
  rw [hx₁, ← Equiv.sum_comp (tvPointEquiv hδ hΔ)]
  have hterm : ∀ j : Fin 4,
      |(tvPerturbedStep hδ hΔ hη0 hη_lt (tvPointEquiv hδ hΔ i) (tvPointEquiv hδ hΔ j)).toReal -
        (tvExactD2Step (tvDataset δ Δ) (by rw [tvDataset_card hδ hΔ]; omega)
          (tvPointEquiv hδ hΔ i) (tvPointEquiv hδ hΔ j)).toReal| =
      if j = i then 0 else if j = tvPartner i then η else η / 2 := fun j ↦ by
    have hq_real :
        (tvPerturbedStep hδ hΔ hη0 hη_lt (tvPointEquiv hδ hΔ i) (tvPointEquiv hδ hΔ j)).toReal =
        if j = i then 0
        else if j = tvPartner i then δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) + η
        else (1 - δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) - η) / 2 := by
      simp only [tvPerturbedStep, PMF.ofFintype_apply, Equiv.symm_apply_apply]
      rw [ENNReal.toReal_ofReal]
      split_ifs
      · exact le_rfl
      · positivity
      · linarith
    rw [hq_real, tvExactD2Step_apply hδ hΔ i j]
    by_cases hji : j = i
    · simp [hji]
    · by_cases hjp : j = tvPartner i
      · simp only [hjp, tvPartner_ne_self i, ↓reduceIte, add_sub_cancel_left]
        exact abs_of_pos hη0
      · simp only [hji, hjp, ↓reduceIte]
        have hdiff : (1 - δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) - η) / 2 -
            Δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) = -(η / 2) := by linarith [ht_sub]
        rw [hdiff, abs_neg, abs_of_pos (by linarith)]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Fin.sum_univ_four]
  clear_value i
  fin_cases i <;> simp [tvPartner] <;> ring

/-- Expected approximation ratio lower bound on `tvDataset δ Δ`:
$\frac{\mathbf{E}_q[\varphi(X, C)]}{\mathrm{OPT}_2(X)} \ge 2 \eta \frac{\Delta^2}{\delta^2}$
(`main.tex:1271-1279`). -/
theorem tvPerturbedStep_ratio_ge {δ Δ η : ℝ} (hδ : 0 < δ) (hΔ0 : 0 < Δ)
    (hΔ2 : 2 * δ ^ 2 ≤ Δ ^ 2) (hη0 : 0 < η) (hη_lt : η < 1 - δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2)) :
    let X := tvDataset δ Δ
    have _ : Nonempty X := ⟨⟨tvPoint δ Δ 0, tvPoint_mem_tvDataset δ Δ 0⟩⟩
    2 * η * (Δ ^ 2 / δ ^ 2) ≤
      twoRoundExpectedCost X (Cslib.Probability.PMF.uniformOfFintype X)
        (tvPerturbedStep hδ (by nlinarith) hη0 hη_lt) / optCost X 2 := by
  have hΔ : δ < Δ := by nlinarith
  have _ : Nonempty (tvDataset δ Δ) := ⟨⟨tvPoint δ Δ 0, tvPoint_mem_tvDataset δ Δ 0⟩⟩
  change 2 * η * (Δ ^ 2 / δ ^ 2) ≤
    twoRoundExpectedCost (tvDataset δ Δ) (Cslib.Probability.PMF.uniformOfFintype (tvDataset δ Δ))
      (tvPerturbedStep hδ hΔ hη0 hη_lt) / optCost (tvDataset δ Δ) 2
  rw [tvDataset_optCost_eq hδ hΔ0 hΔ2]
  have hinner : ∀ i : Fin 4,
      2 * η * Δ ^ 2 ≤
        ∑ x₂ : tvDataset δ Δ,
          (tvPerturbedStep hδ hΔ hη0 hη_lt (tvPointEquiv hδ hΔ i) x₂).toReal *
            kmeansCost (tvDataset δ Δ) {(tvPointEquiv hδ hΔ i).1, x₂.1} := by
    intro i
    rw [← Equiv.sum_comp (tvPointEquiv hδ hΔ)]
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin 4 ↦
        (tvPerturbedStep hδ hΔ hη0 hη_lt (tvPointEquiv hδ hΔ i) (tvPointEquiv hδ hΔ j)).toReal *
          kmeansCost (tvDataset δ Δ) {(tvPointEquiv hδ hΔ i).1, (tvPointEquiv hδ hΔ j).1})
      (fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (kmeansCost_nonneg _ _))
      (Finset.mem_univ (tvPartner i))
    refine le_trans ?_ hsingle
    have hcost_pair : kmeansCost (tvDataset δ Δ) {tvPoint δ Δ i, tvPoint δ Δ (tvPartner i)} =
        2 * Δ ^ 2 := by
      rw [kmeansCost_eq_sum, tvDataset,
        Finset.sum_image (fun a _ b _ h ↦ tvPoint_injective hδ hΔ h), Fin.sum_univ_four]
      have hpc : ∀ r : Fin 4,
          pointCost (tvPoint δ Δ r) {tvPoint δ Δ i, tvPoint δ Δ (tvPartner i)} =
            if r = i ∨ r = tvPartner i then 0 else Δ ^ 2 := fun r ↦ by
        by_cases hr : r = i ∨ r = tvPartner i
        · simp only [hr, ↓reduceIte]
          rcases hr with rfl | rfl
          · exact pointCost_eq_zero_of_mem (Finset.mem_insert_self _ _)
          · exact pointCost_eq_zero_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · simp only [hr, ↓reduceIte]
          push Not at hr
          have hne1 : r ≠ i := hr.1
          have hne2 : r ≠ tvPartner i := hr.2
          have hne3 : i ≠ tvPartner r := by
            fin_cases i <;> fin_cases r <;> simp [tvPartner] at hne1 hne2 ⊢
          have hne4 : tvPartner i ≠ tvPartner r := by
            fin_cases i <;> fin_cases r <;> simp [tvPartner] at hne1 hne2 ⊢
          rw [pointCost_eq_inf' _ (Finset.insert_nonempty _ _),
            Finset.inf'_insert (H := Finset.singleton_nonempty _),
            Finset.inf'_singleton, tvPoint_norm_sq hδ hΔ r i,
            tvPoint_norm_sq hδ hΔ r (tvPartner i)]
          simp [hne1, hne2, hne3, hne4]
      simp_rw [hpc]
      fin_cases i <;> simp [tvPartner] <;> ring
    have hq_partner : η ≤
        (tvPerturbedStep hδ hΔ hη0 hη_lt (tvPointEquiv hδ hΔ i)
          (tvPointEquiv hδ hΔ (tvPartner i))).toReal := by
      have hne_p : tvPartner i ≠ i := tvPartner_ne_self i
      simp only [tvPerturbedStep, PMF.ofFintype_apply, Equiv.symm_apply_apply, hne_p, ↓reduceIte]
      have ht0 : 0 ≤ δ ^ 2 / (δ ^ 2 + 2 * Δ ^ 2) := by positivity
      rw [ENNReal.toReal_ofReal (by linarith)]
      linarith
    change 2 * η * Δ ^ 2 ≤
      (tvPerturbedStep hδ hΔ hη0 hη_lt (tvPointEquiv hδ hΔ i)
        (tvPointEquiv hδ hΔ (tvPartner i))).toReal *
        kmeansCost (tvDataset δ Δ) {tvPoint δ Δ i, tvPoint δ Δ (tvPartner i)}
    rw [hcost_pair]
    nlinarith [sq_nonneg Δ]
  have hcost_lb : 2 * η * Δ ^ 2 ≤
      twoRoundExpectedCost (tvDataset δ Δ) (Cslib.Probability.PMF.uniformOfFintype (tvDataset δ Δ))
        (tvPerturbedStep hδ hΔ hη0 hη_lt) := by
    unfold twoRoundExpectedCost
    rw [← Equiv.sum_comp (tvPointEquiv hδ hΔ)]
    have hunif : ∀ x₁ : tvDataset δ Δ,
        (Cslib.Probability.PMF.uniformOfFintype (tvDataset δ Δ) x₁).toReal = 1 / 4 := fun x₁ ↦ by
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_coe, tvDataset_card hδ hΔ]
      norm_num
    simp_rw [hunif]
    calc
      2 * η * Δ ^ 2 = ∑ _i : Fin 4, (1 / 4 : ℝ) * (2 * η * Δ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin 4, (1 / 4 : ℝ) * ∑ x₂ : tvDataset δ Δ,
            (tvPerturbedStep hδ hΔ hη0 hη_lt (tvPointEquiv hδ hΔ i) x₂).toReal *
              kmeansCost (tvDataset δ Δ) {(tvPointEquiv hδ hΔ i).1, x₂.1} :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hinner i) (by norm_num)
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [le_div_iff₀ hδ2]
  have heq : 2 * η * (Δ ^ 2 / δ ^ 2) * δ ^ 2 = 2 * η * Δ ^ 2 := by
    field_simp [ne_of_gt hδ2]
  linarith

/-- **Theorem 5.6 (`thm:tv-no-guarantee`, `main.tex:1217-1282`)**:
For every $0 < \eta < 1$ and every $M \in \mathbb{R}$, there is a Euclidean $2$-means instance
$X \subset \mathbb{R}^3$ and a support-preserving round-2 sampling rule within total variation
distance $\eta$ of exact $D^2$-sampling whose expected approximation ratio exceeds $M$. -/
theorem tv_no_guarantee {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (M : ℝ) :
    ∃ (X : Finset (EuclideanSpace ℝ (Fin 3))) (hcard : 2 ≤ X.card)
      (qStep : X → PMF X),
      0 < optCost X 2 ∧
      (∀ x₁ : X, (qStep x₁).support = (tvExactD2Step X hcard x₁).support) ∧
      (∀ x₁ : X, dist (qStep x₁) (tvExactD2Step X hcard x₁) ≤ η) ∧
      M < twoRoundExpectedCost X
        (let _ : Nonempty X := ⟨⟨(Finset.card_pos.mp (by omega)).choose,
          (Finset.card_pos.mp (by omega)).choose_spec⟩⟩
        Cslib.Probability.PMF.uniformOfFintype X) qStep / optCost X 2 := by
  let Δ : ℝ := max 2 (max ((1 - η)⁻¹) ((max M 0 + 1) / (2 * η) + 1))
  have hΔ_ge2 : 2 ≤ Δ := le_max_left _ _
  have hΔ_ge_inv : (1 - η)⁻¹ ≤ Δ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hΔ_ge_M : (max M 0 + 1) / (2 * η) + 1 ≤ Δ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hΔ_pos : 0 < Δ := by linarith
  have hΔ2 : 2 * (1 : ℝ) ^ 2 ≤ Δ ^ 2 := by nlinarith
  have hΔ_gt1 : (1 : ℝ) < Δ := by linarith
  have hη_lt : η < 1 - (1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + 2 * Δ ^ 2) := by
    have hden : 0 < 1 + 2 * Δ ^ 2 := by positivity
    have h1m : 0 < 1 - η := by linarith
    have h2Δ : (1 - η)⁻¹ < 1 + 2 * Δ ^ 2 := by
      have : Δ ≤ Δ ^ 2 := by nlinarith
      linarith
    have hlt : 1 / (1 + 2 * Δ ^ 2) < 1 - η := by
      rw [div_lt_iff₀ hden]
      have hmul := mul_lt_mul_of_pos_left h2Δ h1m
      rwa [mul_inv_cancel₀ (ne_of_gt h1m)] at hmul
    simpa only [one_pow] using (by linarith : η < 1 - 1 / (1 + 2 * Δ ^ 2))
  have hcard : 2 ≤ (tvDataset 1 Δ).card := by rw [tvDataset_card zero_lt_one hΔ_gt1]; omega
  refine ⟨tvDataset 1 Δ, hcard, tvPerturbedStep zero_lt_one hΔ_gt1 hη0 hη_lt, ?_, ?_, ?_, ?_⟩
  · rw [tvDataset_optCost_eq zero_lt_one hΔ_pos hΔ2]; norm_num
  · intro x₁; exact tvPerturbedStep_support_eq zero_lt_one hΔ_gt1 hη0 hη_lt x₁
  · intro x₁; exact le_of_eq (tvPerturbedStep_dist_eq zero_lt_one hΔ_gt1 hη0 hη_lt x₁)
  · have hratio := tvPerturbedStep_ratio_ge zero_lt_one hΔ_pos hΔ2 hη0 hη_lt
    have hbound : M < 2 * η * (Δ ^ 2 / 1 ^ 2) := by
      have hMle : max M 0 + 1 ≤ 2 * η * Δ := by
        have h1 : (max M 0 + 1) / (2 * η) ≤ Δ := by linarith
        linarith [(div_le_iff₀ (by positivity : 0 < 2 * η)).mp h1]
      have hΔle : Δ ≤ Δ ^ 2 := by nlinarith
      have hM : M ≤ max M 0 := le_max_left M 0
      nlinarith
    have heq_unif :
        (let _ : Nonempty (tvDataset 1 Δ) := ⟨⟨(Finset.card_pos.mp (by omega)).choose,
          (Finset.card_pos.mp (by omega)).choose_spec⟩⟩
        Cslib.Probability.PMF.uniformOfFintype (tvDataset 1 Δ)) =
        (let _ : Nonempty (tvDataset 1 Δ) := ⟨⟨tvPoint 1 Δ 0, tvPoint_mem_tvDataset 1 Δ 0⟩⟩
        Cslib.Probability.PMF.uniformOfFintype (tvDataset 1 Δ)) := by
      ext x; simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    rw [heq_unif]
    exact lt_of_lt_of_le hbound hratio

/-- **Corollary 5.7 (`cor:vanishing-tv`, `main.tex:1284-1302`)**:
There is a sequence of $2$-means instances $X_n \subset \mathbb{R}^3$ and support-preserving
round-2 sampling rules $q_n$ whose TV distance to exact $D^2$-sampling tends to $0$ while the
expected approximation ratio tends to $+\infty$. -/
theorem vanishing_tv_unbounded_ratio :
    ∃ (X : ℕ → Finset (EuclideanSpace ℝ (Fin 3)))
      (hcard : ∀ n, 2 ≤ (X n).card)
      (qStep : ∀ n, X n → PMF (X n))
      (η : ℕ → ℝ),
      (∀ n (x₁ : X n), (qStep n x₁).support = (tvExactD2Step (X n) (hcard n) x₁).support) ∧
      (∀ n (x₁ : X n), dist (qStep n x₁) (tvExactD2Step (X n) (hcard n) x₁) = η n) ∧
      Tendsto η atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        twoRoundExpectedCost (X n)
          (let _ : Nonempty (X n) := ⟨⟨(Finset.card_pos.mp (by have := hcard n; omega)).choose,
            (Finset.card_pos.mp (by have := hcard n; omega)).choose_spec⟩⟩
          Cslib.Probability.PMF.uniformOfFintype (X n)) (qStep n) / optCost (X n) 2)
        atTop atTop := by
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  let η : ℕ → ℝ := fun n ↦ (R n)⁻¹
  have hR_ge2 : ∀ n, 2 ≤ R n := fun n ↦ by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_gt1 : ∀ n, (1 : ℝ) < R n := fun n ↦ by linarith [hR_ge2 n]
  have hR2 : ∀ n, 2 * (1 : ℝ) ^ 2 ≤ (R n) ^ 2 := fun n ↦ by nlinarith [hR_ge2 n]
  have hη0 : ∀ n, 0 < η n := fun n ↦ inv_pos.mpr (by linarith [hR_ge2 n])
  have hη_lt : ∀ n, η n < 1 - (1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + 2 * (R n) ^ 2) := fun n ↦ by
    have h2 := hR_ge2 n
    have hden : 0 < 1 + 2 * (R n) ^ 2 := by positivity
    have h1 : η n ≤ 1 / 2 := by
      dsimp only [η]
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h2' : (1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + 2 * (R n) ^ 2) ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  refine ⟨fun n ↦ tvDataset 1 (R n),
    fun n ↦ by rw [tvDataset_card zero_lt_one (hR_gt1 n)]; omega,
    fun n ↦ tvPerturbedStep zero_lt_one (hR_gt1 n) (hη0 n) (hη_lt n),
    η,
    fun n x₁ ↦ tvPerturbedStep_support_eq zero_lt_one (hR_gt1 n) (hη0 n) (hη_lt n) x₁,
    fun n x₁ ↦ tvPerturbedStep_dist_eq zero_lt_one (hR_gt1 n) (hη0 n) (hη_lt n) x₁,
    ?_, ?_⟩
  · -- `Tendsto η atTop (𝓝 0)`
    have hR_top : Tendsto R atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hR_top
  · -- `Tendsto ratio atTop atTop`
    have h2R_top : Tendsto (fun n ↦ 2 * R n) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two
    refine tendsto_atTop_mono (fun n ↦ ?_) h2R_top
    have hratio :=
      tvPerturbedStep_ratio_ge zero_lt_one (by linarith [hR_ge2 n]) (hR2 n) (hη0 n) (hη_lt n)
    have hsimp : 2 * η n * ((R n) ^ 2 / 1 ^ 2) = 2 * R n := by
      have hne : R n ≠ 0 := by linarith [hR_ge2 n]
      dsimp only [η]
      field_simp [hne]
    have hcard_pos : (tvDataset 1 (R n)).Nonempty :=
      Finset.card_pos.mp (by rw [tvDataset_card zero_lt_one (hR_gt1 n)]; omega)
    have heq_unif :
        (let _ : Nonempty (tvDataset 1 (R n)) := ⟨⟨hcard_pos.choose, hcard_pos.choose_spec⟩⟩
        Cslib.Probability.PMF.uniformOfFintype (tvDataset 1 (R n))) =
        (let _ : Nonempty (tvDataset 1 (R n)) :=
          ⟨⟨tvPoint 1 (R n) 0, tvPoint_mem_tvDataset 1 (R n) 0⟩⟩
        Cslib.Probability.PMF.uniformOfFintype (tvDataset 1 (R n))) := by
      ext x; simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    rw [heq_unif]
    linarith [hratio]

end Papers.arxiv_2608_02318

end
