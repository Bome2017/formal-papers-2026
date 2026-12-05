module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ataleshvara Bhargava, "Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem",
arXiv:2608.18356 (staged 2026-08-18), https://arxiv.org/abs/2608.18356. Original paper
copyright (c) 2026 Ataleshvara Bhargava, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_18356.Defs

import PaperLib.Analysis.Fourier.SincKernel
import PaperLib.NumberTheory.ExponentialSum.PowerPhase
import Papers.arxiv_2608_18356.MeanValue
import Papers.arxiv_2608_18356.SingularIntegral

/-!
# Asymptotics for the Real-Exponent Waring Inequality

Formalizes the Davenport--Heilbronn asymptotic formula for the real-exponent Waring inequality
$|\sum_{i=1}^s x_i^\theta - \Lambda| < \tau$ and the resulting bound on the minimum number of
variables $\widetilde{G}_0(\theta)$ (Corollary 1.1, `\label{cor:Gbound}`), together with the
non-integrality sharpness check, from Ataleshvara Bhargava, *Mean Value Estimates for a
Real-Exponent Analogue of Waring's Problem* (`arXiv:2608.18356`,
`MeanValEstimates.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.18356».hasIneqWaringAsymptotic_of_general`: general asymptotic formula
  for `ineqWaringCount s θ τ Λ` from a sequence of admissible Diophantine pairs.
- `Papers.«arxiv-2608.18356».hasIneqWaringAsymptotic_of_le`: asymptotic formula for all
  non-integer $\theta > 3$ and $s \ge \theta^2 + 9\theta^{3/2}$.
- `Papers.«arxiv-2608.18356».minVarsIneqWaring_le`: Corollary 1.1 (`\label{cor:Gbound}`),
  $\widetilde{G}_0(\theta) \le \theta^2 + 9\theta^{3/2} + 1$.
- `Papers.«arxiv-2608.18356».not_hasIneqWaringAsymptotic_one` and
  `Papers.«arxiv-2608.18356».two_le_minVarsIneqWaring`: nontriviality witness
  `2 ≤ minVarsIneqWaring θ`.
- `Papers.«arxiv-2608.18356».not_hasIneqWaringAsymptotic_of_intCast`: sharpness witness showing
  that `HasIneqWaringAsymptotic s k` fails for every integer $k \ge 1$.

## Source correspondence

Corresponds to `MeanValEstimates.tex` (`arXiv:2608.18356`):
- `\label{cor:Gbound}` and surrounding text (lines 123--135):
  `Papers.«arxiv-2608.18356».hasIneqWaringAsymptotic_of_general`,
  `Papers.«arxiv-2608.18356».hasIneqWaringAsymptotic_of_le`,
  `Papers.«arxiv-2608.18356».minVarsIneqWaring_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_18356

open CircleMethod MeasureTheory Set
open scoped BigOperators

/-! ### 1. Elementary norm, exponential-sum, and box-counting helpers -/

private lemma norm_pow_sub_pow_le {P : ℝ} (hP : 0 ≤ P) {u v : ℂ} (hu : ‖u‖ ≤ P)
    (hv : ‖v‖ ≤ P) : ∀ s : ℕ, ‖u ^ s - v ^ s‖ ≤ (s : ℝ) * P ^ (s - 1) * ‖u - v‖
  | 0 => by simp
  | s + 1 => by
    have hid : u ^ (s + 1) - v ^ (s + 1) = u * (u ^ s - v ^ s) + (u - v) * v ^ s := by ring
    have ih := norm_pow_sub_pow_le hP hu hv s
    have htri : ‖u ^ (s + 1) - v ^ (s + 1)‖ ≤
        ‖u‖ * ‖u ^ s - v ^ s‖ + ‖u - v‖ * ‖v‖ ^ s := by
      rw [hid]
      exact (norm_add_le _ _).trans (add_le_add (by rw [norm_mul])
        (by rw [norm_mul, norm_pow]))
    have hbd : ‖u‖ * ‖u ^ s - v ^ s‖ + ‖u - v‖ * ‖v‖ ^ s ≤
        P * ((s : ℝ) * P ^ (s - 1) * ‖u - v‖) + ‖u - v‖ * P ^ s :=
      add_le_add
        (mul_le_mul hu ih (norm_nonneg _) hP)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv s) (norm_nonneg _))
    refine htri.trans (hbd.trans_eq ?_)
    rcases s with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [show P * (((k : ℝ) + 1) * P ^ k * ‖u - v‖) =
          ((k : ℝ) + 1) * (P * P ^ k) * ‖u - v‖ by ring, ← pow_succ']
      ring

private lemma realExpSumOn_neg (θ : ℝ) (I : Finset ℤ) (α : ℝ) :
    realExpSumOn θ I (-α) = star (realExpSumOn θ I α) := by
  rw [realExpSumOn_def, realExpSumOn_def, star_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [neg_mul, star_stdExp]

private lemma norm_realExpSumOn_Ioc_zero_le {θ P : ℝ} (hP : 0 ≤ P) (α : ℝ) :
    ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ≤ P := by
  rw [realExpSumOn_Ioc_zero_eq_sum_Icc]
  have h1 : ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ ≤ (⌊P⌋₊ : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [Nat.card_Icc])
  exact h1.trans (Nat.floor_le hP)

private lemma prod_stdExp_univ : ∀ {s : ℕ} (f : Fin s → ℝ),
    ∏ i : Fin s, stdExp (f i) = stdExp (∑ i : Fin s, f i)
  | 0, _ => by simp
  | s + 1, f => by
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, prod_stdExp_univ (fun i ↦ f i.succ), stdExp_add]

private lemma ineqWaringCount_eq_card_box_filter {s : ℕ} {θ τ Λ : ℝ} (hθ : 0 < θ)
    (hΛτ : τ ≤ Λ) (hΛ : 0 < Λ) :
    let P : ℝ := (2 * Λ) ^ θ⁻¹
    let box := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊
    ineqWaringCount s θ τ Λ =
      (box.filter fun x ↦ |∑ i : Fin s, (x i : ℝ) ^ θ - Λ| < τ).card := by
  classical
  intro P box
  have hP_pos : 0 < P := Real.rpow_pos_of_pos (by linarith) _
  have hPθ : P ^ θ = 2 * Λ := Real.rpow_inv_rpow (by linarith) hθ.ne'
  have hset : {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ |∑ i : Fin s, (x i : ℝ) ^ θ - Λ| < τ} =
      ↑(box.filter fun x ↦ |∑ i : Fin s, (x i : ℝ) ^ θ - Λ| < τ) := by
    ext x
    simp only [Set.mem_ofPred, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_Icc, box]
    refine ⟨fun ⟨hx1, hx2⟩ ↦ ⟨fun i ↦ ⟨hx1 i, ?_⟩, hx2⟩,
      fun ⟨hxbox, hx2⟩ ↦ ⟨fun i ↦ (hxbox i).1, hx2⟩⟩
    have hsum_lt : ∑ j : Fin s, (x j : ℝ) ^ θ < P ^ θ := by
      linarith [(abs_lt.mp hx2).2]
    have hsingle : (x i : ℝ) ^ θ < P ^ θ :=
      lt_of_le_of_lt (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.mem_univ i)) hsum_lt
    by_contra hnot
    have hlt_P : P < (x i : ℝ) :=
      (Nat.lt_floor_add_one P).trans_le (by exact_mod_cast (by omega : ⌊P⌋₊ + 1 ≤ x i))
    have hpow_lt : P ^ θ < (x i : ℝ) ^ θ := Real.rpow_lt_rpow hP_pos.le hlt_P hθ
    linarith
  rw [ineqWaringCount_def, hset, Set.ncard_coe_finset]

private lemma ineqWaringCount_sandwich {s : ℕ} {θ τ η Λ : ℝ} (hθ : 0 < θ) (hη : 0 < η)
    (hΛτ : τ ≤ Λ) (hΛ : 0 < Λ) :
    let P : ℝ := (2 * Λ) ^ θ⁻¹
    let box := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊
    let S_trap : ℝ → ℝ := fun a ↦
      ∑ x ∈ box, Fourier.trapWindow a η (∑ i : Fin s, (x i : ℝ) ^ θ - Λ)
    S_trap (τ - η) ≤ (ineqWaringCount s θ τ Λ : ℝ) ∧
      (ineqWaringCount s θ τ Λ : ℝ) ≤ S_trap (τ + η) := by
  classical
  intro P box S_trap
  rw [ineqWaringCount_eq_card_box_filter hθ hΛτ hΛ, Finset.card_filter, Nat.cast_sum]
  have hind : ∀ x : Fin s → ℕ,
      ((if |∑ i : Fin s, (x i : ℝ) ^ θ - Λ| < τ then 1 else 0 : ℕ) : ℝ) =
        Set.indicator (Set.Ioo (-τ) τ) (fun _ ↦ (1 : ℝ))
          (∑ i : Fin s, (x i : ℝ) ^ θ - Λ) := fun x ↦ by
    by_cases hx : |∑ i : Fin s, (x i : ℝ) ^ θ - Λ| < τ
    · have hx' : ∑ i : Fin s, (x i : ℝ) ^ θ - Λ ∈ Set.Ioo (-τ) τ := abs_lt.mp hx
      simp [hx, hx']
    · have hx' : ∑ i : Fin s, (x i : ℝ) ^ θ - Λ ∉ Set.Ioo (-τ) τ := fun h ↦ hx (abs_lt.mpr h)
      simp [hx, hx']
  simp_rw [hind]
  exact ⟨Finset.sum_le_sum fun x _ ↦ Fourier.trapWindow_sub_le_indicator_Ioo hη _,
    Finset.sum_le_sum fun x _ ↦ Fourier.indicator_Ioo_le_trapWindow_add hη _⟩

private lemma integrable_mul_trapFourier_complex {g : ℝ → ℂ} (hg : Continuous g)
    {C a η : ℝ} (hη : η ≠ 0) (hbd : ∀ α : ℝ, ‖g α‖ ≤ C) :
    Integrable (fun α : ℝ ↦ g α * (Fourier.trapFourier a η α : ℂ)) := by
  refine ((Fourier.integrable_trapFourier a hη).norm.const_mul C).mono'
    (hg.mul (Complex.continuous_ofReal.comp
      (Fourier.continuous_trapFourier a η))).aestronglyMeasurable
    (.of_forall fun α ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbd α) (abs_nonneg _)

private lemma integrable_mul_abs_trapFourier {g : ℝ → ℝ} (hg : Continuous g)
    (hg_nn : ∀ α : ℝ, 0 ≤ g α) {C a η : ℝ} (hη : η ≠ 0) (hbd : ∀ α : ℝ, g α ≤ C) :
    Integrable (fun α : ℝ ↦ g α * |Fourier.trapFourier a η α|) := by
  refine ((Fourier.integrable_trapFourier a hη).abs.const_mul C).mono'
    (hg.mul (Fourier.continuous_trapFourier a η).abs).aestronglyMeasurable
    (.of_forall fun α ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hg_nn α) (abs_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbd α) (abs_nonneg _)

private lemma setIntegral_mul_abs_trapFourier_le {g : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    {a η A : ℝ} (ha0 : 0 ≤ a) (haA : a ≤ A)
    (hg_int : Integrable (fun α : ℝ ↦ g α * |Fourier.trapFourier a η α|))
    (hgS : IntegrableOn g S) (hg_nn : ∀ α : ℝ, 0 ≤ g α) :
    ∫ α in S, g α * |Fourier.trapFourier a η α| ≤ (2 * A) * ∫ α in S, g α := by
  have hm := setIntegral_mono_on hg_int.integrableOn (hgS.const_mul (2 * A)) hS fun α _ ↦ by
    have htrap := (Fourier.abs_trapFourier_le_two_mul ha0 η α).trans
      (show 2 * a ≤ 2 * A by linarith)
    exact (mul_le_mul_of_nonneg_left htrap (hg_nn α)).trans_eq (by ring)
  rwa [integral_const_mul] at hm

private lemma trapWindow_sum_eq_integral {s : ℕ} {θ P a η Λ : ℝ} (ha : 0 ≤ a) (hη : 0 < η) :
    ((∑ x ∈ Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊,
        Fourier.trapWindow a η (∑ i : Fin s, (x i : ℝ) ^ θ - Λ) : ℝ) : ℂ) =
      ∫ α : ℝ, realExpSumOn θ (intFinsetIoc 0 P) α ^ s * stdExp (-α * Λ) *
        (Fourier.trapFourier a η α : ℂ) := by
  let box := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊
  have hint_x : ∀ x ∈ box, Integrable (fun α : ℝ ↦
      stdExp ((∑ i : Fin s, (x i : ℝ) ^ θ - Λ) * α) * (Fourier.trapFourier a η α : ℂ)) :=
    fun x _ ↦ integrable_mul_trapFourier_complex (by fun_prop) hη.ne'
      (fun α ↦ (norm_stdExp _).le)
  calc ((∑ x ∈ box, Fourier.trapWindow a η (∑ i : Fin s, (x i : ℝ) ^ θ - Λ) : ℝ) : ℂ)
      = ∑ x ∈ box, (Fourier.trapWindow a η (∑ i : Fin s, (x i : ℝ) ^ θ - Λ) : ℂ) := by
          push_cast; rfl
    _ = ∑ x ∈ box, ∫ α : ℝ, stdExp ((∑ i : Fin s, (x i : ℝ) ^ θ - Λ) * α) *
          (Fourier.trapFourier a η α : ℂ) :=
          Finset.sum_congr rfl fun x _ ↦ (Fourier.integral_stdExp_mul_trapFourier ha hη _).symm
    _ = ∫ α : ℝ, ∑ x ∈ box, stdExp ((∑ i : Fin s, (x i : ℝ) ^ θ - Λ) * α) *
          (Fourier.trapFourier a η α : ℂ) := (integral_finsetSum box hint_x).symm
    _ = ∫ α : ℝ, realExpSumOn θ (intFinsetIoc 0 P) α ^ s * stdExp (-α * Λ) *
          (Fourier.trapFourier a η α : ℂ) := by
          refine integral_congr_ae (.of_forall fun α ↦ ?_)
          dsimp only; rw [← Finset.sum_mul]; congr 1
          have hterm : ∀ x ∈ box,
              stdExp ((∑ i : Fin s, (x i : ℝ) ^ θ - Λ) * α) =
                (∏ i : Fin s, stdExp (α * (x i : ℝ) ^ θ)) * stdExp (-α * Λ) := fun x _ ↦ by
            rw [sub_mul, Finset.sum_mul, sub_eq_add_neg, stdExp_add, prod_stdExp_univ]
            congr 1
            · congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
            · congr 1; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]; congr 1
          have hprod := (Finset.prod_univ_sum (fun (_ : Fin s) ↦ Finset.Icc 1 ⌊P⌋₊)
            (fun _ y ↦ stdExp (α * (y : ℝ) ^ θ))).symm
          rw [hprod, Finset.prod_const, Finset.card_fin, ← realExpSumOn_Ioc_zero_eq_sum_Icc]

/-! ### 2. Dyadic frequency-shell tail bound and major/minor-arc comparison -/

private lemma integral_realExpSumOn_pow_mul_trapFourier_ge_le
    {θ : ℝ} {r : ℕ} {η ε₀ : ℝ} (hη : 0 < η)
    (hfull : ∃ C > 0, ∀ P κ : ℝ, 1 ≤ P → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) ≤
        C * κ * P ^ (2 * (r : ℝ) - θ + ε₀)) :
    ∃ K > 0, ∀ (a P R₀ : ℝ), 1 ≤ P → 1 ≤ R₀ →
      ∫ α in {α : ℝ | R₀ ≤ |α|},
        ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) * |Fourier.trapFourier a η α| ≤
        K * R₀ ^ (-2 : ℝ) * P ^ (2 * (r : ℝ) - θ + ε₀) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := hfull
  refine ⟨(16 / 3 : ℝ) * C * (Real.pi ^ 3 * η ^ 2)⁻¹, by positivity,
    fun a P R₀ hP hR₀ ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀
  let f : ℝ → ℂ := fun α ↦ realExpSumOn θ (intFinsetIoc 0 P) α
  let g : ℝ → ℝ := fun α ↦ ‖f α‖ ^ (2 * r) * |Fourier.trapFourier a η α|
  have hg_int : Integrable g :=
    integrable_mul_abs_trapFourier (by fun_prop)
      (fun _ ↦ pow_nonneg (norm_nonneg _) _) hη.ne'
      (fun α ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_realExpSumOn_Ioc_zero_le hP_pos.le α) _)
  have hg_even : ∀ α : ℝ, g (-α) = g α := fun α ↦ by
    dsimp [g, f]; rw [realExpSumOn_neg, norm_star, Fourier.trapFourier_neg_right]
  have hS_eq : {α : ℝ | R₀ ≤ |α|} = Set.Iic (-R₀) ∪ Set.Ici R₀ := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
    rcases le_total 0 α with hα | hα
    · rw [abs_of_nonneg hα]
      exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ by linarith) id⟩
    · rw [abs_of_nonpos hα]
      exact ⟨fun h ↦ Or.inl (by linarith), fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h1 ↦ by
        linarith)⟩
  have hS_disj : Disjoint (Set.Iic (-R₀)) (Set.Ici R₀) :=
    Set.disjoint_left.mpr fun α h1 h2 ↦ by
      rw [Set.mem_Iic] at h1; rw [Set.mem_Ici] at h2; linarith [hR₀_pos]
  have hneg_eq : ∫ α in Set.Iic (-R₀), g α = ∫ α in Set.Ici R₀, g α := by
    rw [← integral_comp_neg_Ioi R₀ g, setIntegral_congr_set Ioi_ae_eq_Ici]
    exact setIntegral_congr_fun measurableSet_Ici fun α _ ↦ hg_even α
  have hS_split : ∫ α in {α : ℝ | R₀ ≤ |α|}, g α = 2 * ∫ α in Set.Ici R₀, g α := by
    rw [hS_eq, setIntegral_union hS_disj measurableSet_Ici hg_int.integrableOn
      hg_int.integrableOn, hneg_eq, two_mul]
  let T : ℕ → Set ℝ := fun j ↦ Set.Ico ((2 : ℝ) ^ j * R₀) ((2 : ℝ) ^ (j + 1) * R₀)
  have hT_meas : ∀ j : ℕ, MeasurableSet (T j) := fun _ ↦ measurableSet_Ico
  have hT_disj : Pairwise (Function.onFun Disjoint T) := by
    have hlt : ∀ {j k : ℕ}, j < k → Disjoint (T j) (T k) := fun {j k} hjk ↦
      Set.disjoint_left.mpr fun α h1 h2 ↦ by
        have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ one_le_two hjk
        have hle : (2 : ℝ) ^ (j + 1) * R₀ ≤ (2 : ℝ) ^ k * R₀ :=
          mul_le_mul_of_nonneg_right hpow hR₀_pos.le
        exact absurd (h1.2.trans_le hle) (not_lt.mpr h2.1)
    intro j k hne
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact hlt hjk
    · exact (hlt hkj).symm
  have hT_union : (⋃ j : ℕ, T j) = Set.Ici R₀ := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici, T]
    constructor
    · rintro ⟨j, hj1, _⟩
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
      exact (le_mul_of_one_le_left hR₀_pos.le h1).trans hj1
    · intro hα
      classical
      have hex : ∃ k : ℕ, α < (2 : ℝ) ^ k * R₀ := by
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (α / R₀) one_lt_two
        exact ⟨k, (div_lt_iff₀ hR₀_pos).mp hk⟩
      let k : ℕ := Nat.find hex
      have hk_spec : α < (2 : ℝ) ^ k * R₀ := Nat.find_spec hex
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at hk_spec
        linarith
      refine ⟨k - 1, ?_, ?_⟩
      · have hnot : ¬ α < (2 : ℝ) ^ (k - 1) * R₀ :=
          Nat.find_min hex (Nat.sub_lt hk1 zero_lt_one)
        exact not_lt.mp hnot
      · rwa [Nat.sub_add_cancel hk1]
  have hIci_tsum : ∫ α in Set.Ici R₀, g α = ∑' j : ℕ, ∫ α in T j, g α := by
    rw [← hT_union]
    exact integral_iUnion hT_meas hT_disj hg_int.integrableOn
  let M : ℝ := 2 * C * (Real.pi ^ 3 * η ^ 2)⁻¹ * R₀ ^ (-2 : ℝ) * P ^ (2 * (r : ℝ) - θ + ε₀)
  have hM_nn : 0 ≤ M := by positivity
  have hshell_bd : ∀ j : ℕ, ∫ α in T j, g α ≤ M * (1 / 4 : ℝ) ^ j := by
    intro j
    let κ : ℝ := (2 : ℝ) ^ (j + 1) * R₀
    have hκ_ge1 : 1 ≤ κ := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ one_le_two
      exact one_le_mul_of_one_le_of_one_le h2 hR₀
    let c_j : ℝ := (Real.pi ^ 3 * η ^ 2)⁻¹ * (R₀ ^ 3)⁻¹ / (8 : ℝ) ^ j
    have hcj_nn : 0 ≤ c_j := by positivity
    have hpt_j : ∀ α ∈ T j, g α ≤ c_j * ‖f α‖ ^ (2 * r) := fun α hα ↦ by
      have h2jR_pos : 0 < (2 : ℝ) ^ j * R₀ := by positivity
      have hα_pos : 0 < α := h2jR_pos.trans_le hα.1
      have htrap_le := Fourier.abs_trapFourier_le_cubic a hη hα_pos.ne'
      have hpow3 : ((2 : ℝ) ^ j * R₀) ^ 3 ≤ |α| ^ 3 := by
        rw [abs_of_pos hα_pos]
        exact pow_le_pow_left₀ h2jR_pos.le hα.1 3
      have hcubic_le : 1 / (Real.pi ^ 3 * η ^ 2 * |α| ^ 3) ≤ c_j := by
        have hinv := one_div_le_one_div_of_le (by positivity : 0 < Real.pi ^ 3 * η ^ 2 *
          ((2 : ℝ) ^ j * R₀) ^ 3) (mul_le_mul_of_nonneg_left hpow3 (by positivity))
        refine hinv.trans_eq ?_
        dsimp [c_j]
        rw [mul_pow, show ((2 : ℝ) ^ j) ^ 3 = (8 : ℝ) ^ j by
          rw [← pow_mul, mul_comm j 3, pow_mul]; norm_num]
        field_simp [Real.pi_ne_zero, hη.ne', hR₀_pos.ne']
      calc g α = |Fourier.trapFourier a η α| * ‖f α‖ ^ (2 * r) := by dsimp [g]; ring
        _ ≤ c_j * ‖f α‖ ^ (2 * r) :=
            mul_le_mul_of_nonneg_right (htrap_le.trans hcubic_le) (pow_nonneg (norm_nonneg _) _)
    have hint_f : IntegrableOn (fun α : ℝ ↦ ‖f α‖ ^ (2 * r)) (Set.Icc (-κ) κ) :=
      ((continuous_realExpSumOn θ (intFinsetIoc 0 P)).norm.pow
        (2 * r)).continuousOn.integrableOn_compact isCompact_Icc
    have hT_sub : T j ⊆ Set.Icc (-κ) κ := fun α hα ↦ by
      have hα_nn : 0 ≤ α := (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j * R₀).trans hα.1
      exact ⟨by linarith [show 0 ≤ κ by positivity], hα.2.le⟩
    have hTj_int : IntegrableOn (fun α : ℝ ↦ ‖f α‖ ^ (2 * r)) (T j) := hint_f.mono_set hT_sub
    have h1 : ∫ α in T j, g α ≤ c_j * ∫ α in T j, ‖f α‖ ^ (2 * r) := by
      have hmono := setIntegral_mono_on hg_int.integrableOn (hTj_int.const_mul c_j)
        (hT_meas j) hpt_j
      rwa [integral_const_mul] at hmono
    have h2 : ∫ α in T j, ‖f α‖ ^ (2 * r) ≤ ∫ α in Set.Icc (-κ) κ, ‖f α‖ ^ (2 * r) :=
      setIntegral_mono_set hint_f (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)
        hT_sub.eventuallySubset
    have h3 : ∫ α in Set.Icc (-κ) κ, ‖f α‖ ^ (2 * r) ≤
        C * κ * P ^ (2 * (r : ℝ) - θ + ε₀) := hC_bd P κ hP hκ_ge1
    have hR₀_inv : (R₀ ^ 3)⁻¹ * R₀ = R₀ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hR₀_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hR₀_pos.ne']
    have h2_pow : (2 : ℝ) ^ (j + 1) / (8 : ℝ) ^ j = 2 * (1 / 4 : ℝ) ^ j := by
      rw [pow_succ', show (8 : ℝ) = 2 * 4 by norm_num, mul_pow, div_pow, one_pow]
      field_simp
    calc ∫ α in T j, g α
        ≤ c_j * (C * κ * P ^ (2 * (r : ℝ) - θ + ε₀)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hcj_nn)
      _ = 2 * C * (Real.pi ^ 3 * η ^ 2)⁻¹ * ((R₀ ^ 3)⁻¹ * R₀) *
            P ^ (2 * (r : ℝ) - θ + ε₀) * ((2 : ℝ) ^ (j + 1) / (8 : ℝ) ^ j / 2) := by
          dsimp [c_j, κ]; ring
      _ = M * (1 / 4 : ℝ) ^ j := by
          rw [hR₀_inv, h2_pow]
          dsimp [M]; ring
  have hgeom_sum : Summable (fun j : ℕ ↦ M * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  have hshell_sum : Summable (fun j : ℕ ↦ ∫ α in T j, g α) :=
    Summable.of_nonneg_of_le (fun j ↦ setIntegral_nonneg (hT_meas j) fun α _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (abs_nonneg _)) hshell_bd hgeom_sum
  have htsum_le : ∑' j : ℕ, ∫ α in T j, g α ≤ M * (4 / 3 : ℝ) := by
    refine (hshell_sum.tsum_le_tsum hshell_bd hgeom_sum).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hS_split, hIci_tsum]
  calc 2 * ∑' j : ℕ, ∫ α in T j, g α
      ≤ 2 * (M * (4 / 3 : ℝ)) := by linarith
    _ = (16 / 3 : ℝ) * C * (Real.pi ^ 3 * η ^ 2)⁻¹ * R₀ ^ (-2 : ℝ) *
          P ^ (2 * (r : ℝ) - θ + ε₀) := by
        dsimp [M]; ring

private lemma exists_norm_trapSum_sub_oscIntegral_le
    {θ : ℝ} (hθ : 1 < θ) (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ))
    {r s : ℕ} (hs_tail : 1 ≤ s - 2 * r) (hs_gt : θ < (s : ℝ)) {η A : ℝ}
    (hη : 0 < η) (hA : 0 < A)
    (hfull : ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ P κ : ℝ, 1 ≤ P → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) ≤
        C * κ * P ^ (2 * (r : ℝ) - θ + ε)) :
    ∃ γ > 0, ∃ M > 0, ∀ {P Λ a : ℝ}, 1 ≤ P → 0 ≤ a → a ≤ A →
      ‖∫ α : ℝ,
          (realExpSumOn θ (intFinsetIoc 0 P) α ^ s - realOscIntegral θ P α ^ s) *
            stdExp (-α * Λ) * (Fourier.trapFourier a η α : ℂ)‖ ≤
        M * P ^ ((s : ℝ) - θ - γ) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) < (s : ℝ) := hθ.trans hs_gt
    exact_mod_cast this.le
  have h2rs : 2 * r ≤ s := by omega
  obtain ⟨K_I, hK_I_pos, hI_tail⟩ := setIntegral_compl_Icc_norm_realOscIntegral_pow_le hθ hs_gt
  let γ_I : ℝ := ((s : ℝ) / θ - 1) / 4
  have hγ_I : 0 < γ_I := by
    dsimp [γ_I]
    rw [div_pos_iff_of_pos_right (by norm_num), sub_pos, lt_div_iff₀ hθ0]
    linarith [hs_gt]
  obtain ⟨σ₁, hσ₁_pos, C₁, hC₁_pos, hf_vdc⟩ :=
    norm_sum_Icc_one_stdExp_rpow_le hθ hθ_nint (by norm_num : (0 : ℝ) < 1 / 4)
  let σ_mid : ℝ := σ₁ / 2
  have hσ_mid : 0 < σ_mid := half_pos hσ₁_pos
  obtain ⟨C_mid, hC_mid_pos, hmid_bd⟩ := hfull σ_mid hσ_mid
  obtain ⟨K_mid, hK_mid_pos, hmid_tail⟩ :=
    integral_realExpSumOn_pow_mul_trapFourier_ge_le hη (hfull σ_mid hσ_mid)
  let δ' : ℝ := ((Nat.ceil θ : ℝ) - θ) / 4
  have hθ_lt_ceil : θ < (Nat.ceil θ : ℝ) :=
    lt_of_le_of_ne (Nat.le_ceil θ) (by exact_mod_cast hθ_nint (Nat.ceil θ))
  have hδ'_pos : 0 < δ' := by dsimp [δ']; linarith
  obtain ⟨K_far, hK_far_pos, hfar_tail⟩ :=
    integral_realExpSumOn_pow_mul_trapFourier_ge_le hη (hfull δ' hδ'_pos)
  let γ : ℝ := min (1 / 2 : ℝ) (min γ_I (min σ_mid δ'))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (lt_min hγ_I (lt_min hσ_mid hδ'_pos))
  let M_maj : ℝ := 4 * A * (s : ℝ) * (2 + 2 * Real.pi)
  let M_I : ℝ := 2 * A * K_I
  let M_mid : ℝ := C₁ ^ (s - 2 * r) * (2 * A * C_mid + K_mid)
  let M : ℝ := M_maj + M_I + M_mid + K_far
  refine ⟨γ, hγ_pos, M, by positivity, fun {P Λ a} hP ha0 haA ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  let f : ℝ → ℂ := fun α ↦ realExpSumOn θ (intFinsetIoc 0 P) α
  let I : ℝ → ℂ := fun α ↦ realOscIntegral θ P α
  let g : ℝ → ℂ := fun α ↦
    (f α ^ s - I α ^ s) * stdExp (-α * Λ) * (Fourier.trapFourier a η α : ℂ)
  let h_f : ℝ → ℝ := fun α ↦ ‖f α‖ ^ s * |Fourier.trapFourier a η α|
  let h_I : ℝ → ℝ := fun α ↦ ‖I α‖ ^ s * |Fourier.trapFourier a η α|
  let h_f2r : ℝ → ℝ := fun α ↦ ‖f α‖ ^ (2 * r) * |Fourier.trapFourier a η α|
  have hf_le : ∀ α : ℝ, ‖f α‖ ≤ P := norm_realExpSumOn_Ioc_zero_le hP_pos.le
  have hI_le : ∀ α : ℝ, ‖I α‖ ≤ P := norm_realOscIntegral_le hP_pos.le
  have hg_int : Integrable g :=
    integrable_mul_trapFourier_complex (g := fun α ↦ (f α ^ s - I α ^ s) * stdExp (-α * Λ))
      (C := 2 * P ^ s) (by fun_prop) hη.ne' fun α ↦ by
        rw [norm_mul, norm_stdExp, mul_one]
        exact (norm_sub_le _ _).trans (by
          rw [norm_pow, norm_pow]
          linarith [pow_le_pow_left₀ (norm_nonneg _) (hf_le α) s,
            pow_le_pow_left₀ (norm_nonneg _) (hI_le α) s])
  have hhf_int : Integrable h_f :=
    integrable_mul_abs_trapFourier (by fun_prop) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
      hη.ne' (fun α ↦ pow_le_pow_left₀ (norm_nonneg _) (hf_le α) s)
  have hhI_int : Integrable h_I :=
    integrable_mul_abs_trapFourier (by fun_prop) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
      hη.ne' (fun α ↦ pow_le_pow_left₀ (norm_nonneg _) (hI_le α) s)
  have hhf2r_int : Integrable h_f2r :=
    integrable_mul_abs_trapFourier (by fun_prop) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
      hη.ne' (fun α ↦ pow_le_pow_left₀ (norm_nonneg _) (hf_le α) _)
  let δ₀ : ℝ := P ^ (-θ + 1 / 4 : ℝ)
  let R₁ : ℝ := P ^ δ'
  let A₀ : Set ℝ := Set.Icc (-δ₀) δ₀
  let B₁ : Set ℝ := Set.Icc (-R₁) R₁
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hP_pos _
  have hδ₀_le1 : δ₀ ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hP (by linarith)).trans_eq (Real.rpow_zero P)
  have hR₁_ge1 : 1 ≤ R₁ := Real.one_le_rpow hP hδ'_pos.le
  have hA₀_sub_B₁ : A₀ ⊆ B₁ := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hsplit_g : ∫ α : ℝ, g α = (∫ α in A₀, g α) + (∫ α in A₀ᶜ, g α) :=
    (integral_add_compl measurableSet_Icc hg_int).symm
  have hmaj_bd : ‖∫ α in A₀, g α‖ ≤ M_maj * P ^ ((s : ℝ) - θ - γ) := by
    have hP14 : 1 ≤ P ^ (1 / 4 : ℝ) := Real.one_le_rpow hP (by norm_num)
    let Cmaj : ℝ := 2 * A * (s : ℝ) * P ^ (s - 1) * ((2 + 2 * Real.pi) * P ^ (1 / 4 : ℝ))
    have hpt_maj : ∀ α ∈ A₀, ‖g α‖ ≤ Cmaj := fun α hα ↦ by
      have hα_abs : |α| ≤ δ₀ := abs_le.mpr hα
      have hfI : ‖f α - I α‖ ≤ (2 + 2 * Real.pi) * P ^ (1 / 4 : ℝ) := by
        have h1 := norm_sum_stdExp_rpow_sub_realOscIntegral_le hθ hP α
        rw [← realExpSumOn_Ioc_zero_eq_sum_Icc] at h1
        have h2 : |α| * P ^ θ ≤ P ^ (1 / 4 : ℝ) := by
          calc |α| * P ^ θ ≤ δ₀ * P ^ θ := mul_le_mul_of_nonneg_right hα_abs (by positivity)
            _ = P ^ (1 / 4 : ℝ) := by
                dsimp [δ₀]; rw [← Real.rpow_add hP_pos]; congr 1; ring
        have h3 : 2 + 2 * Real.pi * |α| * P ^ θ ≤ (2 + 2 * Real.pi) * P ^ (1 / 4 : ℝ) := by
          nlinarith [Real.pi_pos]
        exact h1.trans h3
      have hpow_diff : ‖f α ^ s - I α ^ s‖ ≤
          (s : ℝ) * P ^ (s - 1) * ((2 + 2 * Real.pi) * P ^ (1 / 4 : ℝ)) :=
        (norm_pow_sub_pow_le hP_pos.le (hf_le α) (hI_le α) s).trans
          (mul_le_mul_of_nonneg_left hfI (by positivity))
      have htrap_le : |Fourier.trapFourier a η α| ≤ 2 * A :=
        (Fourier.abs_trapFourier_le_two_mul ha0 η α).trans (by linarith)
      rw [norm_mul, norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
      calc ‖f α ^ s - I α ^ s‖ * |Fourier.trapFourier a η α|
          ≤ ((s : ℝ) * P ^ (s - 1) * ((2 + 2 * Real.pi) * P ^ (1 / 4 : ℝ))) * (2 * A) :=
            mul_le_mul hpow_diff htrap_le (abs_nonneg _) (by positivity)
        _ = Cmaj := by dsimp [Cmaj]; ring
    have hint_maj : ∫ α in A₀, ‖g α‖ ≤ 2 * δ₀ * Cmaj := by
      have hm := setIntegral_mono_on hg_int.norm.integrableOn
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc hpt_maj
      refine hm.trans_eq ?_
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    have hPs1 : P ^ (s - 1) = P ^ ((s : ℝ) - 1) := by
      rw [← Real.rpow_natCast P (s - 1), Nat.cast_sub hs1, Nat.cast_one]
    have hPexp_maj : δ₀ * P ^ (s - 1) * P ^ (1 / 4 : ℝ) = P ^ ((s : ℝ) - θ - 1 / 2) := by
      rw [hPs1]; dsimp [δ₀]
      rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; congr 1; ring
    have hPγ_maj : P ^ ((s : ℝ) - θ - 1 / 2) ≤ P ^ ((s : ℝ) - θ - γ) :=
      Real.rpow_le_rpow_of_exponent_le hP
        (by linarith [min_le_left (1 / 2 : ℝ) (min γ_I (min σ_mid δ'))])
    calc ‖∫ α in A₀, g α‖
        ≤ ∫ α in A₀, ‖g α‖ := norm_integral_le_integral_norm _
      _ ≤ 2 * δ₀ * Cmaj := hint_maj
      _ = M_maj * (δ₀ * P ^ (s - 1) * P ^ (1 / 4 : ℝ)) := by dsimp [M_maj, Cmaj]; ring
      _ = M_maj * P ^ ((s : ℝ) - θ - 1 / 2) := by rw [hPexp_maj]
      _ ≤ M_maj * P ^ ((s : ℝ) - θ - γ) := mul_le_mul_of_nonneg_left hPγ_maj (by positivity)
  have hI_tail_bd : ∫ α in A₀ᶜ, h_I α ≤ M_I * P ^ ((s : ℝ) - θ - γ) := by
    have hIpow_int : Integrable (fun α : ℝ ↦ ‖I α‖ ^ s) :=
      (integrable_realOscIntegral_pow hθ hs_gt hP_pos.le).norm.congr
        (.of_forall fun α ↦ by dsimp [I]; rw [norm_pow])
    have h1 : ∫ α in A₀ᶜ, h_I α ≤ (2 * A) * ∫ α in A₀ᶜ, ‖I α‖ ^ s :=
      setIntegral_mul_abs_trapFourier_le measurableSet_Icc.compl ha0 haA hhI_int
        hIpow_int.integrableOn fun _ ↦ pow_nonneg (norm_nonneg _) _
    have h2 : ∫ α in A₀ᶜ, ‖I α‖ ^ s ≤ K_I * δ₀ ^ (1 - (s : ℝ) / θ) :=
      hI_tail P hP_pos.le δ₀ hδ₀_pos
    have hδ₀_exp : δ₀ ^ (1 - (s : ℝ) / θ) = P ^ ((s : ℝ) - θ - γ_I) := by
      dsimp [δ₀, γ_I]; rw [← Real.rpow_mul hP_pos.le]; congr 1; field_simp [hθ0.ne']; ring
    have hPγ_I : P ^ ((s : ℝ) - θ - γ_I) ≤ P ^ ((s : ℝ) - θ - γ) :=
      Real.rpow_le_rpow_of_exponent_le hP
        (by linarith [show γ ≤ γ_I from (min_le_right _ _).trans (min_le_left _ _)])
    calc ∫ α in A₀ᶜ, h_I α
        ≤ (2 * A) * (K_I * δ₀ ^ (1 - (s : ℝ) / θ)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = M_I * P ^ ((s : ℝ) - θ - γ_I) := by rw [hδ₀_exp]; dsimp [M_I]; ring
      _ ≤ M_I * P ^ ((s : ℝ) - θ - γ) := mul_le_mul_of_nonneg_left hPγ_I (by positivity)
  have hf_mid_bd : ∫ α in B₁ \ A₀, h_f α ≤ M_mid * P ^ ((s : ℝ) - θ - γ) := by
    let D : ℝ := C₁ ^ (s - 2 * r) * P ^ ((s : ℝ) - 2 * (r : ℝ) - σ₁)
    have hD_nn : 0 ≤ D := by positivity
    have hpt_mid : ∀ α ∈ B₁ \ A₀, h_f α ≤ D * h_f2r α := fun α hα ↦ by
      have hα_lo : P ^ (-θ + 1 / 4 : ℝ) ≤ |α| := by
        have hnot : ¬ α ∈ A₀ := hα.2
        rw [Set.mem_Icc, ← abs_le] at hnot
        exact (not_le.mp hnot).le
      have hα_hi : |α| ≤ P ^ (((Nat.ceil θ : ℝ) - θ) / 4) := abs_le.mpr hα.1
      have hvdc : ‖f α‖ ≤ C₁ * P ^ (1 - σ₁) := by
        dsimp [f]; rw [realExpSumOn_Ioc_zero_eq_sum_Icc]; exact hf_vdc P α hP hα_lo hα_hi
      have hpow_rem : ‖f α‖ ^ (s - 2 * r) ≤ D := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hvdc (s - 2 * r)
        rw [mul_pow, ← Real.rpow_natCast (P ^ (1 - σ₁)) (s - 2 * r),
          ← Real.rpow_mul hP_pos.le] at h1
        have hexp_le : (1 - σ₁) * ((s - 2 * r : ℕ) : ℝ) ≤ (s : ℝ) - 2 * (r : ℝ) - σ₁ := by
          have hs2r_ge1 : (1 : ℝ) ≤ ((s - 2 * r : ℕ) : ℝ) := by exact_mod_cast hs_tail
          have hsub_cast : ((s - 2 * r : ℕ) : ℝ) = (s : ℝ) - 2 * (r : ℝ) := by
            rw [Nat.cast_sub h2rs]; push_cast; rfl
          nlinarith [hσ₁_pos]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hP hexp_le) (by positivity))
      calc h_f α = ‖f α‖ ^ (s - 2 * r + 2 * r) * |Fourier.trapFourier a η α| := by
            dsimp [h_f]; rw [Nat.sub_add_cancel h2rs]
        _ = ‖f α‖ ^ (s - 2 * r) * h_f2r α := by dsimp [h_f2r]; rw [pow_add]; ring
        _ ≤ D * h_f2r α := mul_le_mul_of_nonneg_right hpow_rem
            (mul_nonneg (pow_nonneg (norm_nonneg _) _) (abs_nonneg _))
    have hm_mid : ∫ α in B₁ \ A₀, h_f α ≤ D * ∫ α in B₁ \ A₀, h_f2r α := by
      have hm := setIntegral_mono_on hhf_int.integrableOn (hhf2r_int.integrableOn.const_mul D)
        (measurableSet_Icc.diff measurableSet_Icc) hpt_mid
      rwa [integral_const_mul] at hm
    have hsub_le_all : ∫ α in B₁ \ A₀, h_f2r α ≤ ∫ α : ℝ, h_f2r α :=
      setIntegral_le_integral hhf2r_int (.of_forall fun _ ↦
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (abs_nonneg _))
    have hall_split : ∫ α : ℝ, h_f2r α =
        (∫ α in Set.Icc (-1 : ℝ) 1, h_f2r α) + (∫ α in (Set.Icc (-1 : ℝ) 1)ᶜ, h_f2r α) :=
      (integral_add_compl measurableSet_Icc hhf2r_int).symm
    have hIcc1_bd : ∫ α in Set.Icc (-1 : ℝ) 1, h_f2r α ≤
        (2 * A * C_mid) * P ^ (2 * (r : ℝ) - θ + σ_mid) := by
      have hint_f2r : IntegrableOn (fun α : ℝ ↦ ‖f α‖ ^ (2 * r)) (Set.Icc (-1 : ℝ) 1) :=
        ((continuous_realExpSumOn θ (intFinsetIoc 0 P)).norm.pow
          (2 * r)).continuousOn.integrableOn_compact isCompact_Icc
      have h1 : ∫ α in Set.Icc (-1 : ℝ) 1, h_f2r α ≤
          (2 * A) * ∫ α in Set.Icc (-1 : ℝ) 1, ‖f α‖ ^ (2 * r) :=
        setIntegral_mul_abs_trapFourier_le measurableSet_Icc ha0 haA hhf2r_int hint_f2r
          fun _ ↦ pow_nonneg (norm_nonneg _) _
      have h2 := hmid_bd P 1 hP le_rfl
      rw [mul_one] at h2
      calc ∫ α in Set.Icc (-1 : ℝ) 1, h_f2r α
          ≤ (2 * A) * (C_mid * P ^ (2 * (r : ℝ) - θ + σ_mid)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (2 * A * C_mid) * P ^ (2 * (r : ℝ) - θ + σ_mid) := by ring
    have hcompl1_bd : ∫ α in (Set.Icc (-1 : ℝ) 1)ᶜ, h_f2r α ≤
        K_mid * P ^ (2 * (r : ℝ) - θ + σ_mid) := by
      have hsub1 : (Set.Icc (-1 : ℝ) 1)ᶜ ⊆ {α : ℝ | 1 ≤ |α|} := fun α hα ↦ by
        rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le] at hα; exact (not_le.mp hα).le
      have h1 : ∫ α in (Set.Icc (-1 : ℝ) 1)ᶜ, h_f2r α ≤ ∫ α in {α : ℝ | 1 ≤ |α|}, h_f2r α :=
        setIntegral_mono_set hhf2r_int.integrableOn
          (.of_forall fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (abs_nonneg _))
          hsub1.eventuallySubset
      have h2 := hmid_tail a P 1 hP le_rfl
      rw [Real.one_rpow, mul_one] at h2
      exact h1.trans h2
    have hPexp_mid : P ^ ((s : ℝ) - 2 * (r : ℝ) - σ₁) * P ^ (2 * (r : ℝ) - θ + σ_mid) =
        P ^ ((s : ℝ) - θ - σ_mid) := by
      rw [← Real.rpow_add hP_pos]; congr 1; dsimp [σ_mid]; ring
    have hPγ_mid : P ^ ((s : ℝ) - θ - σ_mid) ≤ P ^ ((s : ℝ) - θ - γ) :=
      Real.rpow_le_rpow_of_exponent_le hP
        (by linarith [show γ ≤ σ_mid from
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))])
    calc ∫ α in B₁ \ A₀, h_f α
        ≤ D * ((2 * A * C_mid) * P ^ (2 * (r : ℝ) - θ + σ_mid) +
            K_mid * P ^ (2 * (r : ℝ) - θ + σ_mid)) :=
          hm_mid.trans (mul_le_mul_of_nonneg_left
            (hsub_le_all.trans (hall_split ▸ add_le_add hIcc1_bd hcompl1_bd)) hD_nn)
      _ = M_mid * (P ^ ((s : ℝ) - 2 * (r : ℝ) - σ₁) * P ^ (2 * (r : ℝ) - θ + σ_mid)) := by
          dsimp [D, M_mid]; ring
      _ = M_mid * P ^ ((s : ℝ) - θ - σ_mid) := by rw [hPexp_mid]
      _ ≤ M_mid * P ^ ((s : ℝ) - θ - γ) := mul_le_mul_of_nonneg_left hPγ_mid (by positivity)
  have hf_far_bd : ∫ α in B₁ᶜ, h_f α ≤ K_far * P ^ ((s : ℝ) - θ - γ) := by
    have hpt_far : ∀ α : ℝ, h_f α ≤ P ^ ((s : ℝ) - 2 * (r : ℝ)) * h_f2r α := fun α ↦ by
      have hpow_le : ‖f α‖ ^ (s - 2 * r) ≤ P ^ ((s : ℝ) - 2 * (r : ℝ)) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hf_le α) (s - 2 * r)
        rwa [← Real.rpow_natCast P (s - 2 * r), Nat.cast_sub h2rs, Nat.cast_mul,
          Nat.cast_ofNat] at h1
      calc h_f α = ‖f α‖ ^ (s - 2 * r + 2 * r) * |Fourier.trapFourier a η α| := by
            dsimp [h_f]; rw [Nat.sub_add_cancel h2rs]
        _ = ‖f α‖ ^ (s - 2 * r) * h_f2r α := by dsimp [h_f2r]; rw [pow_add]; ring
        _ ≤ P ^ ((s : ℝ) - 2 * (r : ℝ)) * h_f2r α := mul_le_mul_of_nonneg_right hpow_le
            (mul_nonneg (pow_nonneg (norm_nonneg _) _) (abs_nonneg _))
    have h1 : ∫ α in B₁ᶜ, h_f α ≤ P ^ ((s : ℝ) - 2 * (r : ℝ)) * ∫ α in B₁ᶜ, h_f2r α := by
      have hm := setIntegral_mono_on (hhf_int.integrableOn (s := B₁ᶜ))
        ((hhf2r_int.integrableOn (s := B₁ᶜ)).const_mul (P ^ ((s : ℝ) - 2 * (r : ℝ))))
        measurableSet_Icc.compl fun α _ ↦ hpt_far α
      rwa [integral_const_mul] at hm
    have hsub_far : B₁ᶜ ⊆ {α : ℝ | R₁ ≤ |α|} := fun α hα ↦ by
      rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le] at hα; exact (not_le.mp hα).le
    have h2 : ∫ α in B₁ᶜ, h_f2r α ≤ ∫ α in {α : ℝ | R₁ ≤ |α|}, h_f2r α :=
      setIntegral_mono_set hhf2r_int.integrableOn
        (.of_forall fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (abs_nonneg _))
        hsub_far.eventuallySubset
    have h3 : ∫ α in {α : ℝ | R₁ ≤ |α|}, h_f2r α ≤
        K_far * R₁ ^ (-2 : ℝ) * P ^ (2 * (r : ℝ) - θ + δ') := hfar_tail a P R₁ hP hR₁_ge1
    have hPexp_far : P ^ ((s : ℝ) - 2 * (r : ℝ)) *
        (R₁ ^ (-2 : ℝ) * P ^ (2 * (r : ℝ) - θ + δ')) = P ^ ((s : ℝ) - θ - δ') := by
      dsimp [R₁]; rw [← Real.rpow_mul hP_pos.le, ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
      congr 1; ring
    have hPγ_far : P ^ ((s : ℝ) - θ - δ') ≤ P ^ ((s : ℝ) - θ - γ) :=
      Real.rpow_le_rpow_of_exponent_le hP
        (by linarith [show γ ≤ δ' from
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))])
    calc ∫ α in B₁ᶜ, h_f α
        ≤ P ^ ((s : ℝ) - 2 * (r : ℝ)) * (K_far * R₁ ^ (-2 : ℝ) * P ^ (2 * (r : ℝ) - θ + δ')) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
      _ = K_far * (P ^ ((s : ℝ) - 2 * (r : ℝ)) *
            (R₁ ^ (-2 : ℝ) * P ^ (2 * (r : ℝ) - θ + δ'))) := by ring
      _ = K_far * P ^ ((s : ℝ) - θ - δ') := by rw [hPexp_far]
      _ ≤ K_far * P ^ ((s : ℝ) - θ - γ) := mul_le_mul_of_nonneg_left hPγ_far (by positivity)
  have hf_tail_bd : ∫ α in A₀ᶜ, h_f α ≤ (M_mid + K_far) * P ^ ((s : ℝ) - θ - γ) := by
    have hA₀c_eq : A₀ᶜ = (B₁ \ A₀) ∪ B₁ᶜ := by
      ext α; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
      exact ⟨fun hnot ↦ if hB : α ∈ B₁ then Or.inl ⟨hB, hnot⟩ else Or.inr hB,
        fun h ↦ h.elim (fun h1 ↦ h1.2) fun h2 hA ↦ h2 (hA₀_sub_B₁ hA)⟩
    have hdisj : Disjoint (B₁ \ A₀) B₁ᶜ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1
    rw [hA₀c_eq, setIntegral_union hdisj measurableSet_Icc.compl
      hhf_int.integrableOn hhf_int.integrableOn]
    linarith [hf_mid_bd, hf_far_bd]
  have hcompl_bd : ‖∫ α in A₀ᶜ, g α‖ ≤ (M_I + M_mid + K_far) * P ^ ((s : ℝ) - θ - γ) := by
    have hpt_compl : ∀ α ∈ A₀ᶜ, ‖g α‖ ≤ h_f α + h_I α := fun α _ ↦ by
      rw [norm_mul, norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖f α ^ s - I α ^ s‖ ≤ ‖f α‖ ^ s + ‖I α‖ ^ s :=
        (norm_sub_le _ _).trans (by rw [norm_pow, norm_pow])
      exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (by dsimp [h_f, h_I]; ring)
    have hm := setIntegral_mono_on hg_int.norm.integrableOn (hhf_int.add hhI_int).integrableOn
      measurableSet_Icc.compl hpt_compl
    rw [Pi.add_def, integral_add hhf_int.integrableOn hhI_int.integrableOn] at hm
    calc ‖∫ α in A₀ᶜ, g α‖
        ≤ ∫ α in A₀ᶜ, ‖g α‖ := norm_integral_le_integral_norm _
      _ ≤ (∫ α in A₀ᶜ, h_f α) + ∫ α in A₀ᶜ, h_I α := hm
      _ ≤ (M_I + M_mid + K_far) * P ^ ((s : ℝ) - θ - γ) := by linarith [hI_tail_bd, hf_tail_bd]
  calc ‖∫ α : ℝ, g α‖
      ≤ ‖∫ α in A₀, g α‖ + ‖∫ α in A₀ᶜ, g α‖ := by rw [hsplit_g]; exact norm_add_le _ _
    _ ≤ M * P ^ ((s : ℝ) - θ - γ) := by dsimp [M]; linarith [hmaj_bd, hcompl_bd]

/-! ### 3. Main asymptotic theorems and Corollary 1.1 (`\label{cor:Gbound}`) -/

private lemma hasIneqWaringAsymptotic_of_full_moment
    {θ : ℝ} (hθ : 1 < θ) (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ))
    {r s : ℕ} (hs_tail : 1 ≤ s - 2 * r) (hs_gt : θ < (s : ℝ))
    (hfull : ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ P κ : ℝ, 1 ≤ P → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ (intFinsetIoc 0 P) α‖ ^ (2 * r) ≤
        C * κ * P ^ (2 * (r : ℝ) - θ + ε)) :
    HasIneqWaringAsymptotic s θ := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) < (s : ℝ) := hθ.trans hs_gt
    exact_mod_cast this.le
  rw [hasIneqWaringAsymptotic_def]
  intro τ hτ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c₀ : ℝ := expectedFloorWaringConst s θ
  have hc₀ : 0 < c₀ := expectedFloorWaringConst_pos hs1 hθ0
  let η : ℝ := min (τ / 2) (ε / (12 * c₀))
  have hη : 0 < η := lt_min (half_pos hτ) (div_pos hε (by positivity))
  have hητ : η < τ := (min_le_left _ _).trans_lt (half_lt_self hτ)
  have h3cη : 3 * c₀ * η ≤ ε / 4 := by
    calc 3 * c₀ * η ≤ 3 * c₀ * (ε / (12 * c₀)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 4 := by field_simp [hc₀.ne']; ring
  let A : ℝ := τ + η
  have hA : 0 < A := add_pos hτ hη
  obtain ⟨γ, hγ, M, hM, herr⟩ :=
    exists_norm_trapSum_sub_oscIntegral_le hθ hθ_nint hs_tail hs_gt hη hA hfull
  have hosc :=
    eventually_norm_integral_realOscIntegral_pow_trapFourier_sub_le hθ hs_gt hη hητ
  let q : ℝ := (s : ℝ) / θ - 1
  let errBound : ℝ → ℝ := fun Λ ↦ M * (2 : ℝ) ^ q * (2 * Λ) ^ (-γ / θ)
  have herr_lim : Filter.Tendsto errBound Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun Λ : ℝ ↦ (2 * Λ) ^ (-γ / θ)) Filter.atTop (nhds 0) := by
      have h0 := (tendsto_rpow_neg_atTop (div_pos hγ hθ0)).comp
        (Filter.Tendsto.const_mul_atTop two_pos Filter.tendsto_id)
      simpa [Function.comp_def, neg_div] using h0
    simpa [errBound] using h1.const_mul (M * (2 : ℝ) ^ q)
  have herr_ev : ∀ᶠ Λ : ℝ in Filter.atTop, errBound Λ < ε / 4 :=
    herr_lim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [Filter.eventually_ge_atTop (max 1 τ), hosc, herr_ev]
    with Λ hΛ ⟨hosc_sub, hosc_add⟩ herr_lt
  have hΛ1 : 1 ≤ Λ := (le_max_left 1 τ).trans hΛ
  have hΛτ : τ ≤ Λ := (le_max_right 1 τ).trans hΛ
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
  have hΛq_pos : 0 < Λ ^ q := Real.rpow_pos_of_pos hΛ_pos q
  let P : ℝ := (2 * Λ) ^ θ⁻¹
  have hP_ge1 : 1 ≤ P := Real.one_le_rpow (by linarith) (inv_nonneg.mpr hθ0.le)
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP_ge1
  let box := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊
  let S_trap : ℝ → ℝ := fun a ↦
    ∑ x ∈ box, Fourier.trapWindow a η (∑ i : Fin s, (x i : ℝ) ^ θ - Λ)
  have hsand := ineqWaringCount_sandwich (s := s) hθ0 hη hΛτ hΛ_pos
  have herr_ratio : M * P ^ ((s : ℝ) - θ - γ) / Λ ^ q < ε / 4 := by
    have hP_q : P ^ ((s : ℝ) - θ) = (2 : ℝ) ^ q * Λ ^ q := by
      dsimp [P, q]
      rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * Λ),
        show θ⁻¹ * ((s : ℝ) - θ) = (s : ℝ) / θ - 1 by field_simp [hθ0.ne'],
        Real.mul_rpow zero_le_two hΛ_pos.le]
    have hP_γ : P ^ (-γ) = (2 * Λ) ^ (-γ / θ) := by
      dsimp [P]; rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * Λ)]; congr 1; ring
    have hP_split : P ^ ((s : ℝ) - θ - γ) = P ^ ((s : ℝ) - θ) * P ^ (-γ) := by
      rw [← Real.rpow_add hP_pos]; congr 1
    calc M * P ^ ((s : ℝ) - θ - γ) / Λ ^ q
        = (M * ((2 : ℝ) ^ q * Λ ^ q) * (2 * Λ) ^ (-γ / θ)) / Λ ^ q := by
          rw [hP_split, hP_q, hP_γ]; ring
      _ = errBound Λ := by dsimp [errBound]; field_simp [hΛq_pos.ne']
      _ < ε / 4 := herr_lt
  have hclose : ∀ {a : ℝ}, 0 ≤ a → a ≤ A →
      ‖(∫ α : ℝ, realOscIntegral θ P α ^ s * stdExp (-α * Λ) *
            (Fourier.trapFourier a η α : ℂ)) / ((Λ ^ q : ℝ) : ℂ) -
          (expectedIneqWaringConst s θ τ : ℂ)‖ ≤ 3 * c₀ * η →
      |S_trap a / Λ ^ q - expectedIneqWaringConst s θ τ| < ε / 2 := by
    intro a ha0 haA hosc_a
    have hf_int : Integrable (fun α : ℝ ↦
        realExpSumOn θ (intFinsetIoc 0 P) α ^ s * stdExp (-α * Λ) *
          (Fourier.trapFourier a η α : ℂ)) :=
      integrable_mul_trapFourier_complex
        (g := fun α ↦ realExpSumOn θ (intFinsetIoc 0 P) α ^ s * stdExp (-α * Λ))
        (by fun_prop) hη.ne' fun α ↦ by
          rw [norm_mul, norm_pow, norm_stdExp, mul_one]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_realExpSumOn_Ioc_zero_le hP_pos.le α) s
    have hI_int : Integrable (fun α : ℝ ↦
        realOscIntegral θ P α ^ s * stdExp (-α * Λ) * (Fourier.trapFourier a η α : ℂ)) :=
      integrable_mul_trapFourier_complex
        (g := fun α ↦ realOscIntegral θ P α ^ s * stdExp (-α * Λ))
        (by fun_prop) hη.ne' fun α ↦ by
          rw [norm_mul, norm_pow, norm_stdExp, mul_one]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_realOscIntegral_le hP_pos.le α) s
    have hdiff_int : ((S_trap a : ℂ) -
          ∫ α : ℝ, realOscIntegral θ P α ^ s * stdExp (-α * Λ) *
            (Fourier.trapFourier a η α : ℂ)) =
        ∫ α : ℝ, (realExpSumOn θ (intFinsetIoc 0 P) α ^ s - realOscIntegral θ P α ^ s) *
          stdExp (-α * Λ) * (Fourier.trapFourier a η α : ℂ) := by
      rw [show (S_trap a : ℂ) = ∫ α : ℝ, realExpSumOn θ (intFinsetIoc 0 P) α ^ s *
          stdExp (-α * Λ) * (Fourier.trapFourier a η α : ℂ) from
        trapWindow_sum_eq_integral ha0 hη, ← integral_sub hf_int hI_int]
      refine integral_congr_ae (.of_forall fun α ↦ ?_)
      ring
    have hS_osc : ‖((S_trap a / Λ ^ q : ℝ) : ℂ) -
        (∫ α : ℝ, realOscIntegral θ P α ^ s * stdExp (-α * Λ) *
          (Fourier.trapFourier a η α : ℂ)) / ((Λ ^ q : ℝ) : ℂ)‖ < ε / 4 := by
      rw [Complex.ofReal_div, ← sub_div, hdiff_int, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hΛq_pos]
      exact (div_le_div_of_nonneg_right (herr hP_ge1 ha0 haA) hΛq_pos.le).trans_lt herr_ratio
    have htri : ‖((S_trap a / Λ ^ q : ℝ) : ℂ) - (expectedIneqWaringConst s θ τ : ℂ)‖ < ε / 2 :=
      calc ‖((S_trap a / Λ ^ q : ℝ) : ℂ) - (expectedIneqWaringConst s θ τ : ℂ)‖
          ≤ ‖((S_trap a / Λ ^ q : ℝ) : ℂ) -
                (∫ α : ℝ, realOscIntegral θ P α ^ s * stdExp (-α * Λ) *
                  (Fourier.trapFourier a η α : ℂ)) / ((Λ ^ q : ℝ) : ℂ)‖ +
              ‖(∫ α : ℝ, realOscIntegral θ P α ^ s * stdExp (-α * Λ) *
                  (Fourier.trapFourier a η α : ℂ)) / ((Λ ^ q : ℝ) : ℂ) -
                (expectedIneqWaringConst s θ τ : ℂ)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 4 + ε / 4 := add_lt_add_of_lt_of_le hS_osc (hosc_a.trans h3cη)
        _ = ε / 2 := by ring
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri
  have hlo_close := hclose (sub_pos.mpr hητ).le (by dsimp [A]; linarith) hosc_sub
  have hhi_close := hclose (by dsimp [A]; positivity) le_rfl hosc_add
  have hlo_div : S_trap (τ - η) / Λ ^ q ≤ (ineqWaringCount s θ τ Λ : ℝ) / Λ ^ q :=
    div_le_div_of_nonneg_right hsand.1 hΛq_pos.le
  have hhi_div : (ineqWaringCount s θ τ Λ : ℝ) / Λ ^ q ≤ S_trap (τ + η) / Λ ^ q :=
    div_le_div_of_nonneg_right hsand.2 hΛq_pos.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hlo_close).1], by linarith [(abs_lt.mp hhi_close).2]⟩

/-- **General Waring inequality asymptotic formula**: for any non-integer real exponent
$\theta > 3$, integer $3 \le n \le \lfloor \theta \rfloor$, admissible Diophantine pairs
$(m_k, k)$ for $3 \le k \le n$, integer $r$ satisfying
$\lceil \theta (1 - n^{-1})^{-1} \rceil (\lceil \theta (1 - n^{-1})^{-1} \rceil + 1)
  + 2 \sum_{k=3}^n m_k \le 2r$, and integer $s > 2r$, `HasIneqWaringAsymptotic s θ` holds. -/
theorem hasIneqWaringAsymptotic_of_general {θ : ℝ} (hθ : 3 < θ)
    (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) {n : ℕ} (hn3 : 3 ≤ n) (hnθ : (n : ℝ) ≤ θ)
    (m : ℕ → ℕ) (hadm : ∀ k ∈ Finset.Icc 3 n, IsAdmissibleDiophantinePair (m k) k)
    {r : ℕ}
    (hr : (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
        ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) +
        2 * ((∑ k ∈ Finset.Icc 3 n, m k : ℕ) : ℝ) ≤ 2 * (r : ℝ))
    {s : ℕ} (hs_gt_2r : 2 * r < s) :
    HasIneqWaringAsymptotic s θ := by
  have hs_gt : θ < (s : ℝ) := by
    have hinv_gt1 : 1 < (1 - (n : ℝ)⁻¹)⁻¹ :=
      (one_lt_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))))).mpr
        (sub_lt_self 1 (inv_pos.mpr (by positivity)))
    have hceil : θ < (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) :=
      (lt_mul_of_one_lt_right (by linarith) hinv_gt1).trans_le (Nat.le_ceil _)
    have h1 : θ < (Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) *
        ((Nat.ceil (θ * (1 - (n : ℝ)⁻¹)⁻¹) : ℝ) + 1) := by nlinarith
    have h2r : θ < 2 * (r : ℝ) := by
      linarith [show 0 ≤ 2 * ((∑ k ∈ Finset.Icc 3 n, m k : ℕ) : ℝ) by positivity]
    have h2r_lt_s : 2 * (r : ℝ) < (s : ℝ) := by exact_mod_cast hs_gt_2r
    linarith
  exact hasIneqWaringAsymptotic_of_full_moment (by linarith) hθ_nint (by omega) hs_gt
    (fun _ hε ↦ meanValue_general_full_of_ge hθ one_pos hn3 hnθ m hadm hr hε)

/-- **Main Waring inequality asymptotic formula**: for any non-integer real exponent $\theta > 3$
and any integer $s \ge \theta^2 + 9\theta^{3/2}$, `HasIneqWaringAsymptotic s θ` holds. -/
theorem hasIneqWaringAsymptotic_of_le {θ : ℝ} (hθ : 3 < θ) (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ))
    {s : ℕ} (hs : θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) ≤ (s : ℝ)) :
    HasIneqWaringAsymptotic s θ := by
  have hθ_pos : 0 < θ := by linarith
  have hs_gt : θ < (s : ℝ) := by
    have h1 : θ < θ ^ 2 := by nlinarith
    have h2 : 0 ≤ 9 * θ ^ (3 / 2 : ℝ) := by positivity
    linarith
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) < (s : ℝ) := by linarith
    exact_mod_cast this.le
  let r : ℕ := (s - 1) / 2
  have hs_tail : 1 ≤ s - 2 * r := by dsimp [r]; omega
  have hs_sub2 : (s : ℝ) - 2 ≤ 2 * (r : ℝ) := by
    have hnat : s ≤ 2 * r + 2 := by dsimp [r]; omega
    have hreal : (s : ℝ) ≤ 2 * (r : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have hr_sharp : θ ^ 2 + (7 / 3 : ℝ) * θ ^ (3 / 2 : ℝ) + 6 * θ +
      (20 / 3 : ℝ) * θ ^ (1 / 2 : ℝ) ≤ 2 * (r : ℝ) := by
    linarith [sharp_three_add_two_le_nine_bound hθ]
  exact hasIneqWaringAsymptotic_of_full_moment (by linarith) hθ_nint hs_tail hs_gt
    (fun _ hε ↦ meanValue_sharp_gt_three_full_of_ge hθ one_pos hr_sharp hε)

/-- **Corollary 1.1 (`\label{cor:Gbound}`)**: for any non-integer real $\theta > 3$,
$\widetilde{G}_0(\theta) \le \theta^2 + 9\theta^{3/2} + 1$. -/
theorem minVarsIneqWaring_le {θ : ℝ} (hθ : 3 < θ) (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) :
    (minVarsIneqWaring θ : ℝ) ≤ θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ) + 1 := by
  let B : ℝ := θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  refine minVarsIneqWaring_le_of_forall ⟨⌊B⌋₊ + 1, ?_, fun s hs ↦ ?_⟩
  · have hfl := Nat.floor_le hB_nn
    push_cast; linarith
  · have hlt := Nat.lt_floor_add_one B
    have hs_le : (⌊B⌋₊ + 1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    exact hasIneqWaringAsymptotic_of_le hθ hθ_nint (by dsimp [B] at *; linarith)

/-- **Single-variable obstruction**: for every $\theta > 1$, `HasIneqWaringAsymptotic 1 θ` fails
because gaps between consecutive $n^\theta$ diverge. -/
theorem not_hasIneqWaringAsymptotic_one {θ : ℝ} (hθ : 1 < θ) :
    ¬ HasIneqWaringAsymptotic 1 θ := by
  intro hasymp
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hc_pos : 0 < expectedIneqWaringConst 1 θ (1 / 4) :=
    expectedIneqWaringConst_pos le_rfl hθ0 (by norm_num)
  have htend := (hasIneqWaringAsymptotic_def 1 θ).mp hasymp (1 / 4) (by norm_num)
  let seq : ℕ → ℝ := fun N ↦ ((N : ℝ) ^ θ + ((N + 1 : ℕ) : ℝ) ^ θ) / 2
  have hgap_top : Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ θ - (N : ℝ) ^ θ)
      Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun N : ℕ ↦ θ * (N : ℝ) ^ (θ - 1)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hθ0
        ((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp tendsto_natCast_atTop_atTop)
    refine Filter.tendsto_atTop_mono' _ ?_ hpow
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ θ) (Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) :=
      ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hθ0.le
    have hderiv : ∀ t ∈ Set.Ioo (N : ℝ) ((N + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ ↦ x ^ θ) (θ * t ^ (θ - 1)) t := fun t ht ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_trans hN_pos ht.1).ne')
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ θ)
      (fun t : ℝ ↦ θ * t ^ (θ - 1)) (by push_cast; linarith) hcont hderiv
    rw [show ((N + 1 : ℕ) : ℝ) - (N : ℝ) = 1 by push_cast; ring, div_one] at hmv
    rw [← hmv]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN_pos.le hc.1.le (sub_pos.mpr hθ).le)
      hθ0.le
  have hseq_top : Filter.Tendsto seq Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ θ / 2) Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop hθ0).comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos
    refine Filter.tendsto_atTop_mono (fun N : ℕ ↦ ?_) h1
    dsimp [seq]
    have hnn : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
  have hcomp := htend.comp hseq_top
  have hev_zero : ∀ᶠ N : ℕ in Filter.atTop,
      (ineqWaringCount 1 θ (1 / 4) (seq N) : ℝ) /
        (seq N) ^ (((1 : ℕ) : ℝ) / θ - 1) = 0 := by
    filter_upwards [hgap_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N hgap
    have hemp : {x : Fin 1 → ℕ | (∀ i, 1 ≤ x i) ∧
        |∑ i : Fin 1, (x i : ℝ) ^ θ - seq N| < 1 / 4} = ∅ := by
      ext x; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and, not_lt,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      intro _
      rcases le_or_gt (x 0) N with hxN | hxN
      · have hpow_le : (x 0 : ℝ) ^ θ ≤ (N : ℝ) ^ θ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hxN) hθ0.le
        have hdiff : (x 0 : ℝ) ^ θ - seq N ≤ -1 / 2 := by dsimp [seq]; linarith
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hpow_ge : ((N + 1 : ℕ) : ℝ) ^ θ ≤ (x 0 : ℝ) ^ θ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hxN) hθ0.le
        have hdiff : 1 / 2 ≤ (x 0 : ℝ) ^ θ - seq N := by dsimp [seq]; linarith
        rw [abs_of_nonneg (by linarith)]; linarith
    rw [ineqWaringCount_def, hemp, Set.ncard_empty, Nat.cast_zero, zero_div]
  have hlim0 : Filter.Tendsto
      (fun N : ℕ ↦ (ineqWaringCount 1 θ (1 / 4) (seq N) : ℝ) /
        (seq N) ^ (((1 : ℕ) : ℝ) / θ - 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)
  exact hc_pos.ne' (tendsto_nhds_unique hcomp hlim0)

/-- **Threshold attainment for `minVarsIneqWaring`**: for non-integer `θ > 3` and every integer
`s ≥ minVarsIneqWaring θ`, `HasIneqWaringAsymptotic s θ` holds. -/
theorem hasIneqWaringAsymptotic_of_minVarsIneqWaring_le {θ : ℝ} (hθ : 3 < θ)
    (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) {s : ℕ} (hs : minVarsIneqWaring θ ≤ s) :
    HasIneqWaringAsymptotic s θ := by
  let S : Set ℕ := {s₀ : ℕ | ∀ m : ℕ, s₀ ≤ m → HasIneqWaringAsymptotic m θ}
  have hne : S.Nonempty := ⟨⌊θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ)⌋₊ + 1, fun m hm ↦
    hasIneqWaringAsymptotic_of_le hθ hθ_nint (by
      have hm' : (⌊θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ)⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [Nat.lt_floor_add_one (θ ^ 2 + 9 * θ ^ (3 / 2 : ℝ))])⟩
  exact Nat.sInf_mem hne s hs

/-- **Nontriviality witness for `minVarsIneqWaring`**: for non-integer `θ > 3`,
`2 ≤ minVarsIneqWaring θ`. -/
theorem two_le_minVarsIneqWaring {θ : ℝ} (hθ : 3 < θ) (hθ_nint : ∀ k : ℤ, θ ≠ (k : ℝ)) :
    2 ≤ minVarsIneqWaring θ := by
  by_contra hlt
  exact not_hasIneqWaringAsymptotic_one (by linarith : 1 < θ)
    (hasIneqWaringAsymptotic_of_minVarsIneqWaring_le hθ hθ_nint (by omega))

/-- **Sharpness check for non-integer exponents**: for every $s \ge 1$ and every integer
$k \ge 1$, the asymptotic formula `HasIneqWaringAsymptotic s k` fails (taking $\tau = 1/4$ and
$\Lambda = N + 1/2$ gives `ineqWaringCount = 0`). -/
theorem not_hasIneqWaringAsymptotic_of_intCast {s : ℕ} (hs : 1 ≤ s) {k : ℤ} (hk : 1 ≤ k) :
    ¬ HasIneqWaringAsymptotic s (k : ℝ) := by
  intro hasymp
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hc_pos : 0 < expectedIneqWaringConst s (k : ℝ) (1 / 4) :=
    expectedIneqWaringConst_pos hs hk_pos (by norm_num)
  have htend := (hasIneqWaringAsymptotic_def s (k : ℝ)).mp hasymp (1 / 4) (by norm_num)
  let seq : ℕ → ℝ := fun N ↦ (N : ℝ) + 1 / 2
  have hseq_top : Filter.Tendsto seq Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun N : ℕ ↦ by dsimp [seq]; linarith) tendsto_natCast_atTop_atTop
  have hcomp := htend.comp hseq_top
  have hzero : ∀ N : ℕ, ineqWaringCount s (k : ℝ) (1 / 4) (seq N) = 0 := by
    intro N
    have hk_nat : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hemp : {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧
        |∑ i : Fin s, (x i : ℝ) ^ (k : ℝ) - seq N| < 1 / 4} = ∅ := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      let M : ℕ := ∑ i : Fin s, x i ^ k.toNat
      have hsum : ∑ i : Fin s, (x i : ℝ) ^ (k : ℝ) = (M : ℝ) := by
        dsimp [M]; push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hk_nat, Real.rpow_natCast]
      rw [hsum]
      let d : ℤ := (M : ℤ) - (N : ℤ)
      have hdiff : (M : ℝ) - seq N = (d : ℝ) - 1 / 2 := by
        dsimp [seq, d]; push_cast; ring
      rw [hdiff]
      rcases le_or_gt d 0 with hd | hd
      · have hdR : (d : ℝ) ≤ 0 := by exact_mod_cast hd
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        rw [abs_of_nonneg (by linarith)]; linarith
    rw [ineqWaringCount_def, hemp, Set.ncard_empty]
  have hlim0 : Filter.Tendsto
      (fun N : ℕ ↦ (ineqWaringCount s (k : ℝ) (1 / 4) (seq N) : ℝ) /
        (seq N) ^ ((s : ℝ) / (k : ℝ) - 1)) Filter.atTop (nhds 0) := by
    simp only [hzero, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  exact hc_pos.ne' (tendsto_nhds_unique hcomp hlim0)

end Papers.arxiv_2608_18356
