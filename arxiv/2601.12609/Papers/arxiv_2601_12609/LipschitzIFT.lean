module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Jorge
   Rivera-Noriega, "A class of non-cylindrical domains for parabolic equations",
   arXiv:2601.12609, https://arxiv.org/abs/2601.12609. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Implicit Function Theorem for Lipschitz Functions

Formalization under standard Lean axioms of Theorem 2 (`lipschitz_implicitFunctionTheorem`) of
Alberto Domínguez Corella and Jorge Rivera-Noriega,
*"A class of non-cylindrical domains for parabolic equations"* (`arXiv:2601.12609`),
together with its Euclidean-norm formulation (`lipschitz_implicitFunctionTheorem_euclid`) and a
concrete non-`$C^1$` Lipschitz witness (`lipschitz_implicitFunctionTheorem_witness`).
-/

public section

namespace Papers.arxiv_2601_12609

open Set Metric Topology

/-- **Implicit function theorem for Lipschitz functions.** If `f : U_m × U_n → ℝ^n` is Lipschitz
on `U_m × U_n`, satisfies `f(a, b) = 0`, and obeys the uniform non-degeneracy bound
`K₂ ‖y₁ - y₂‖ ≤ ‖f(x, y₁) - f(x, y₂)‖`, then near `a` the zero locus of `f` in `V_m × U_n` is
the graph of a unique Lipschitz map `φ : V_m → U_n`. -/
theorem lipschitz_implicitFunctionTheorem {m n : ℕ}
    {U_m : Set (EuclideanSpace ℝ (Fin m))} {U_n : Set (EuclideanSpace ℝ (Fin n))}
    (hU_m : IsOpen U_m) (hU_n : IsOpen U_n)
    {a : EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ U_m) (hb : b ∈ U_n)
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfab : f (a, b) = 0)
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hlip : ∀ x₁ ∈ U_m, ∀ y₁ ∈ U_n, ∀ x₂ ∈ U_m, ∀ y₂ ∈ U_n,
      ‖f (x₁, y₁) - f (x₂, y₂)‖ ≤ K₁ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hnondeg : ∀ x ∈ U_m, ∀ y₁ ∈ U_n, ∀ y₂ ∈ U_n,
      K₂ * ‖y₁ - y₂‖ ≤ ‖f (x, y₁) - f (x, y₂)‖) :
    ∃ (V_m : Set (EuclideanSpace ℝ (Fin m)))
      (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)),
      IsOpen V_m ∧ a ∈ V_m ∧ V_m ⊆ U_m ∧
      (∀ x ∈ V_m, φ x ∈ U_n) ∧
      (∃ K > 0, ∀ x₁ ∈ V_m, ∀ x₂ ∈ V_m, ‖φ x₁ - φ x₂‖ ≤ K * ‖x₁ - x₂‖) ∧
      {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ V_m ∧ p.2 ∈ U_n ∧ f p = 0} = {(x, φ x) | x ∈ V_m} ∧
      (∀ φ' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n),
        (∀ x ∈ V_m, φ' x ∈ U_n ∧ f (x, φ' x) = 0) → ∀ x ∈ V_m, φ' x = φ x) := by
  let ε : ℝ := (2 * K₁)⁻¹
  have hε_pos : 0 < ε := inv_pos.2 (by positivity)
  have hεK₁ : ε * K₁ = 1 / 2 := by
    simp only [ε]
    field_simp [hK₁.ne']
  let U := U_m ×ˢ U_n
  have hU_open : IsOpen U := hU_m.prod hU_n
  have habU : (a, b) ∈ U := ⟨ha, hb⟩
  let g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    fun p => (p.1, ε • f p)
  have hg_ab : g (a, b) = (a, 0) := by simp [g, hfab]
  have hg_lip : ∀ p₁ ∈ U, ∀ p₂ ∈ U, ‖g p₁ - g p₂‖ ≤ ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂
    rcases p₁ with ⟨x₁, y₁⟩
    rcases p₂ with ⟨x₂, y₂⟩
    rw [Prod.norm_def, max_le_iff]
    refine ⟨norm_fst_le ((x₁, y₁) - (x₂, y₂)), ?_⟩
    simp only [g, Prod.snd_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have h1 := hlip x₁ hp₁.1 y₁ hp₁.2 x₂ hp₂.1 y₂ hp₂.2
    have hx : ‖x₁ - x₂‖ ≤ ‖(x₁, y₁) - (x₂, y₂)‖ := norm_fst_le ((x₁, y₁) - (x₂, y₂))
    have hy : ‖y₁ - y₂‖ ≤ ‖(x₁, y₁) - (x₂, y₂)‖ := norm_snd_le ((x₁, y₁) - (x₂, y₂))
    calc ε * ‖f (x₁, y₁) - f (x₂, y₂)‖
        ≤ ε * (K₁ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) := mul_le_mul_of_nonneg_left h1 hε_pos.le
      _ = (ε * K₁) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by ring
      _ = (1 / 2) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by rw [hεK₁]
      _ ≤ (1 / 2) * (‖(x₁, y₁) - (x₂, y₂)‖ + ‖(x₁, y₁) - (x₂, y₂)‖) := by linarith
      _ = ‖(x₁, y₁) - (x₂, y₂)‖ := by ring
  have hg_cont : ContinuousOn g U := by
    rw [Metric.continuousOn_iff]
    intro p₁ hp₁ δ hδ
    exact ⟨δ, hδ, fun p₂ hp₂ hp => lt_of_le_of_lt (hg_lip p₂ hp₂ p₁ hp₁) hp⟩
  let L_inv : ℝ := (3 / 2) * (ε * K₂)⁻¹
  have hL_inv_pos : 0 < L_inv := by positivity
  have hg_lower : ∀ p₁ ∈ U, ∀ p₂ ∈ U,
      ‖p₁.1 - p₂.1‖ ≤ ‖g p₁ - g p₂‖ ∧ ‖p₁.2 - p₂.2‖ ≤ L_inv * ‖g p₁ - g p₂‖ := by
    rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩
    have hx_bound : ‖x₁ - x₂‖ ≤ ‖g (x₁, y₁) - g (x₂, y₂)‖ :=
      norm_fst_le (g (x₁, y₁) - g (x₂, y₂))
    have hf_snd : ε * ‖f (x₁, y₁) - f (x₂, y₂)‖ ≤ ‖g (x₁, y₁) - g (x₂, y₂)‖ := by
      have h2 := norm_snd_le (g (x₁, y₁) - g (x₂, y₂))
      simp only [g, Prod.snd_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hε_pos.le] at h2
      exact h2
    have hnd := hnondeg x₁ hx₁ y₁ hy₁ y₂ hy₂
    have hlip_x := hlip x₁ hx₁ y₂ hy₂ x₂ hx₂ y₂ hy₂
    simp only [sub_self, norm_zero, add_zero] at hlip_x
    have htri : ‖f (x₁, y₁) - f (x₁, y₂)‖ ≤
        ‖f (x₁, y₁) - f (x₂, y₂)‖ + ‖f (x₂, y₂) - f (x₁, y₂)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hflip : ‖f (x₂, y₂) - f (x₁, y₂)‖ = ‖f (x₁, y₂) - f (x₂, y₂)‖ := norm_sub_rev _ _
    have h1 : ε * ‖f (x₁, y₂) - f (x₂, y₂)‖ ≤ (1 / 2) * ‖x₁ - x₂‖ := by
      calc ε * ‖f (x₁, y₂) - f (x₂, y₂)‖
          ≤ ε * (K₁ * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hlip_x hε_pos.le
        _ = (ε * K₁) * ‖x₁ - x₂‖ := by ring
        _ = (1 / 2) * ‖x₁ - x₂‖ := by rw [hεK₁]
    have hy_step : (ε * K₂) * ‖y₁ - y₂‖ ≤ (3 / 2) * ‖g (x₁, y₁) - g (x₂, y₂)‖ := by
      have h2 : (ε * K₂) * ‖y₁ - y₂‖ ≤ ε * ‖f (x₁, y₁) - f (x₁, y₂)‖ := by
        calc (ε * K₂) * ‖y₁ - y₂‖ = ε * (K₂ * ‖y₁ - y₂‖) := by ring
          _ ≤ ε * ‖f (x₁, y₁) - f (x₁, y₂)‖ := mul_le_mul_of_nonneg_left hnd hε_pos.le
      nlinarith
    refine ⟨hx_bound, ?_⟩
    have hεK₂ : 0 < ε * K₂ := mul_pos hε_pos hK₂
    calc ‖y₁ - y₂‖ = (ε * K₂)⁻¹ * ((ε * K₂) * ‖y₁ - y₂‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hεK₂.ne', one_mul]
      _ ≤ (ε * K₂)⁻¹ * ((3 / 2) * ‖g (x₁, y₁) - g (x₂, y₂)‖) :=
          mul_le_mul_of_nonneg_left hy_step (inv_nonneg.2 hεK₂.le)
      _ = L_inv * ‖g (x₁, y₁) - g (x₂, y₂)‖ := by simp [L_inv]; ring
  have hg_inj : InjOn g U := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hx, hy⟩ := hg_lower p₁ hp₁ p₂ hp₂
    rw [heq, sub_self, norm_zero] at hx hy
    simp only [mul_zero] at hy
    ext1
    · exact sub_eq_zero.1 (norm_le_zero_iff.1 hx)
    · exact sub_eq_zero.1 (norm_le_zero_iff.1 hy)
  have hg_open : IsOpen (g '' U) :=
    hU_open.image_of_continuousOn_of_injOn
      (E := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
      hg_cont hg_inj rfl
  have hmem_nhds : g '' U ∈ nhds (a, (0 : EuclideanSpace ℝ (Fin n))) :=
    hg_open.mem_nhds ⟨(a, b), habU, hg_ab⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_nhds
  obtain ⟨A, hA, B, hB, hAB⟩ := hmem_nhds
  let V_m := interior A ∩ U_m
  have hVm_open : IsOpen V_m := isOpen_interior.inter hU_m
  have ha_Vm : a ∈ V_m := ⟨mem_interior_iff_mem_nhds.2 hA, ha⟩
  have hVm_sub : V_m ⊆ U_m := inter_subset_right
  have hex : ∀ x ∈ V_m, ∃ y ∈ U_n, f (x, y) = 0 := by
    intro x hx
    have hx0 : (x, (0 : EuclideanSpace ℝ (Fin n))) ∈ g '' U :=
      hAB ⟨interior_subset hx.1, mem_of_mem_nhds hB⟩
    obtain ⟨⟨x', y⟩, ⟨-, hyU⟩, hxy⟩ := hx0
    simp only [g, Prod.mk.injEq, smul_eq_zero, hε_pos.ne', false_or] at hxy
    rcases hxy with ⟨rfl, hfy⟩
    exact ⟨y, hyU, hfy⟩
  classical
  let φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun x => if hx : x ∈ V_m then (hex x hx).choose else b
  have hφ_mem : ∀ x ∈ V_m, φ x ∈ U_n := fun x hx => by
    simp only [φ, hx, ↓reduceDIte]
    exact (hex x hx).choose_spec.1
  have hφ_zero : ∀ x ∈ V_m, f (x, φ x) = 0 := fun x hx => by
    simp only [φ, hx, ↓reduceDIte]
    exact (hex x hx).choose_spec.2
  have huniq_pt : ∀ x ∈ V_m, ∀ y ∈ U_n, f (x, y) = 0 → y = φ x := by
    intro x hx y hy hfy
    have hnd := hnondeg x (hVm_sub hx) y hy (φ x) (hφ_mem x hx)
    rw [hfy, hφ_zero x hx, sub_self, norm_zero] at hnd
    have hle : ‖y - φ x‖ ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  have hφ_lip : ∀ x₁ ∈ V_m, ∀ x₂ ∈ V_m, ‖φ x₁ - φ x₂‖ ≤ L_inv * ‖x₁ - x₂‖ := by
    intro x₁ hx₁ x₂ hx₂
    have hp₁ : (x₁, φ x₁) ∈ U := ⟨hVm_sub hx₁, hφ_mem x₁ hx₁⟩
    have hp₂ : (x₂, φ x₂) ∈ U := ⟨hVm_sub hx₂, hφ_mem x₂ hx₂⟩
    have hstep := (hg_lower (x₁, φ x₁) hp₁ (x₂, φ x₂) hp₂).2
    have hg_diff : ‖g (x₁, φ x₁) - g (x₂, φ x₂)‖ = ‖x₁ - x₂‖ := by
      simp [g, hφ_zero x₁ hx₁, hφ_zero x₂ hx₂, Prod.norm_def]
    simpa [hg_diff] using hstep
  refine ⟨V_m, φ, hVm_open, ha_Vm, hVm_sub, hφ_mem, ⟨L_inv, hL_inv_pos, hφ_lip⟩, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, hfy⟩
      exact ⟨x, hx, rfl, (huniq_pt x hx y hy hfy).symm⟩
    · rintro ⟨x', hx', rfl, rfl⟩
      exact ⟨hx', hφ_mem x' hx', hφ_zero x' hx'⟩
  · intro φ' hφ' x hx
    exact huniq_pt x hx (φ' x) (hφ' x hx).1 (hφ' x hx).2

/-- **Implicit function theorem for Lipschitz functions (Euclidean product norm).**
Formulation matching Equation (1) of `arXiv:2601.12609` using the Euclidean product norm
`Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)`. -/
theorem lipschitz_implicitFunctionTheorem_euclid {m n : ℕ}
    {U_m : Set (EuclideanSpace ℝ (Fin m))} {U_n : Set (EuclideanSpace ℝ (Fin n))}
    (hU_m : IsOpen U_m) (hU_n : IsOpen U_n)
    {a : EuclideanSpace ℝ (Fin m)} {b : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ U_m) (hb : b ∈ U_n)
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfab : f (a, b) = 0)
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hlip : ∀ x₁ ∈ U_m, ∀ y₁ ∈ U_n, ∀ x₂ ∈ U_m, ∀ y₂ ∈ U_n,
      ‖f (x₁, y₁) - f (x₂, y₂)‖ ≤ K₁ * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hnondeg : ∀ x ∈ U_m, ∀ y₁ ∈ U_n, ∀ y₂ ∈ U_n,
      K₂ * ‖y₁ - y₂‖ ≤ ‖f (x, y₁) - f (x, y₂)‖) :
    ∃ (V_m : Set (EuclideanSpace ℝ (Fin m)))
      (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)),
      IsOpen V_m ∧ a ∈ V_m ∧ V_m ⊆ U_m ∧
      (∀ x ∈ V_m, φ x ∈ U_n) ∧
      (∃ K > 0, ∀ x₁ ∈ V_m, ∀ x₂ ∈ V_m, ‖φ x₁ - φ x₂‖ ≤ K * ‖x₁ - x₂‖) ∧
      {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ V_m ∧ p.2 ∈ U_n ∧ f p = 0} = {(x, φ x) | x ∈ V_m} ∧
      (∀ φ' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n),
        (∀ x ∈ V_m, φ' x ∈ U_n ∧ f (x, φ' x) = 0) → ∀ x ∈ V_m, φ' x = φ x) := by
  refine lipschitz_implicitFunctionTheorem hU_m hU_n ha hb hfab hK₁ hK₂ ?_ hnondeg
  intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂
  have hsqrt : Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) ≤ ‖x₁ - x₂‖ + ‖y₁ - y₂‖ :=
    Real.sqrt_le_iff.2
      ⟨by positivity, by nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]⟩
  exact (hlip x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂).trans (mul_le_mul_of_nonneg_left hsqrt hK₁.le)

/-- Concrete non-`$C^1$` Lipschitz witness instantiating `lipschitz_implicitFunctionTheorem_euclid`
at `(0, 0)` on `ℝ¹ × ℝ¹` for `f (x, y) = y - (1 / 2) • |x₀|`. -/
theorem lipschitz_implicitFunctionTheorem_witness :
    let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p => p.2 - (1 / 2 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 => |p.1.ofLp 0|)
    ∃ (V_m : Set (EuclideanSpace ℝ (Fin 1)))
      (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsOpen V_m ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ V_m ∧ V_m ⊆ Set.univ ∧
      (∀ x ∈ V_m, φ x ∈ Set.univ) ∧
      (∃ K > 0, ∀ x₁ ∈ V_m, ∀ x₂ ∈ V_m, ‖φ x₁ - φ x₂‖ ≤ K * ‖x₁ - x₂‖) ∧
      {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        p.1 ∈ V_m ∧ p.2 ∈ Set.univ ∧ f p = 0} = {(x, φ x) | x ∈ V_m} ∧
      (∀ φ' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        (∀ x ∈ V_m, φ' x ∈ Set.univ ∧ f (x, φ' x) = 0) → ∀ x ∈ V_m, φ' x = φ x) := by
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x => (1 / 2 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 => |x.ofLp 0|)
  let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun p => p.2 - g p.1
  have hg_lip : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 1), ‖g x₁ - g x₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have hsub : g x₁ - g x₂ =
        (1 / 2 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 => |x₁.ofLp 0| - |x₂.ofLp 0|) := by
      ext i; simp [g, PiLp.sub_apply, PiLp.smul_apply, mul_sub]
    have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 => |x₁.ofLp 0| - |x₂.ofLp 0|)‖ =
        abs (|x₁.ofLp 0| - |x₂.ofLp 0|) := by
      rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have hcoord : abs (|x₁.ofLp 0| - |x₂.ofLp 0|) ≤ ‖x₁ - x₂‖ :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans <| by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 0
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), hnorm]
    gcongr
  refine lipschitz_implicitFunctionTheorem_euclid isOpen_univ isOpen_univ (mem_univ 0) (mem_univ 0)
    (by ext i; simp) (K₁ := 3 / 2) (K₂ := 1) (by positivity) (by positivity) ?_ ?_
  · intro x₁ _ y₁ _ x₂ _ y₂ _
    set s := Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)
    have hx_le : ‖x₁ - x₂‖ ≤ s := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hy_le : ‖y₁ - y₂‖ ≤ s := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    calc ‖f (x₁, y₁) - f (x₂, y₂)‖
        = ‖(y₁ - y₂) - (g x₁ - g x₂)‖ := by simp only [f]; abel_nf
      _ ≤ ‖y₁ - y₂‖ + ‖g x₁ - g x₂‖ := norm_sub_le _ _
      _ ≤ ‖y₁ - y₂‖ + (1 / 2 : ℝ) * ‖x₁ - x₂‖ := by gcongr; exact hg_lip x₁ x₂
      _ ≤ s + (1 / 2 : ℝ) * s := by gcongr
      _ = (3 / 2 : ℝ) * s := by ring
  · intro x _ y₁ _ y₂ _
    rw [show f (x, y₁) - f (x, y₂) = y₁ - y₂ from by simp only [f]; abel, one_mul]

end Papers.arxiv_2601_12609
