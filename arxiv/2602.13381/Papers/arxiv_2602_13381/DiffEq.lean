/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Kostic, "Multidimensional
   vector-valued $Z$-transform and its applications", arXiv:2602.13381,
   https://arxiv.org/abs/2602.13381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13381.DiffEqCounterexamples

/-!
# Abstract Multidimensional Linear Difference Equations (`arXiv:2602.13381`, Section 4.1)

Formalizes the sharp repaired existence, uniqueness, and application results of Section 4.1
(`subs2`) of Marko Kostic's paper in `namespace Papers.arxiv_2602_13381` under standard Lean
axioms (`opDiscreteConv_mem_domain_of_sup_bounds`, `moves_repaired`, `moves_repaired_nonvacuous`,
`moves_repaired_noncomm_witness`, `moves1_repaired`, `uniqDiffEqOn_submodule`, `iniq_repaired`,
`iniq_init_repaired`, `example_njas`, `hasZTransformOn_gaussian`). See
`Papers/arxiv_2602_13381/DiffEqZan.lean` for `example_zan_kernel_bound` and
`Papers/arxiv_2602_13381/DiffEqCounterexamples.lean` for the literal counterexamples.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section PrivateDiffEqHelpers

private lemma isClosed_graph_toPMap_top {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [T2Space X] (T : X →L[ℂ] X) :
    IsClosed (((T.toLinearMap.toPMap ⊤).graph : Set (X × X))) := by
  have heq : ((T.toLinearMap.toPMap ⊤).graph : Set (X × X)) = {p : X × X | p.2 = T p.1} := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, LinearMap.toPMap_domain,
      LinearMap.toPMap_apply, ContinuousLinearMap.coe_coe, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, _⟩, h1, h2⟩ ↦ by dsimp at h1 h2; rw [← h2, h1],
      fun hy ↦ ⟨⟨x, Submodule.mem_top⟩, rfl, hy.symm⟩⟩
  rw [heq]; exact isClosed_eq continuous_snd (T.continuous.comp continuous_fst)

private lemma applyLinearPMap_toPMap_top {X : Type*} [AddCommGroup X] [Module ℂ X]
    (T : X →ₗ[ℂ] X) (x : X) : applyLinearPMap (T.toPMap ⊤) x = T x := by
  rw [applyLinearPMap_of_mem (show x ∈ (T.toPMap ⊤).domain from Submodule.mem_top)]; rfl

private lemma applyLinearPMap_zero_val {X : Type*} [AddCommGroup X] [Module ℂ X]
    (T : X →ₗ.[ℂ] X) : applyLinearPMap T 0 = 0 := by
  rw [applyLinearPMap_of_mem T.domain.zero_mem]; exact T.map_zero

private lemma linearPMap_ker_eq_bot_iff {X : Type*} [AddCommGroup X] [Module ℂ X]
    (P : X →ₗ.[ℂ] X) : P.ker = ⊥ ↔ ∀ (x : X) (hx : x ∈ P.domain), P ⟨x, hx⟩ = 0 → x = 0 := by
  rw [Submodule.eq_bot_iff]
  exact ⟨fun h x hx h0 ↦ h x (LinearPMap.mem_ker_iff.2 ⟨⟨x, hx⟩, rfl, h0⟩),
    fun h x hx ↦ let ⟨⟨y, hy⟩, hxy, hy0⟩ := LinearPMap.mem_ker_iff.1 hx; hxy ▸ h y hy hy0⟩

private lemma pencilOp_apply_eq_sum {X : Type*} [AddCommGroup X] [Module ℂ X] {n : ℕ}
    (D : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)) (z : Fin n → ℂ) {x : X}
    (hx : x ∈ (pencilOp D A z).domain) :
    pencilOp D A z ⟨x, hx⟩ = ∑ j ∈ D, mvZPow z j • applyLinearPMap (A j) x := by
  rw [pencilOp_apply, ← Finset.sum_attach D]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [applyLinearPMap_of_mem (mem_pencilOp_domain_iff.1 hx j.1 j.2)]

private lemma sum_attach_applyLinearPMap {X : Type*} [AddCommGroup X] [Module ℂ X] {n : ℕ}
    (D : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)) (u : (Fin n → ℤ) → X)
    (h : ∀ j ∈ D, u j ∈ (A j).domain) :
    (∑ j ∈ D.attach, A j.1 ⟨u j.1, h j.1 j.2⟩) = ∑ j ∈ D, applyLinearPMap (A j) (u j) := by
  rw [← Finset.sum_attach D]
  exact Finset.sum_congr rfl fun j _ ↦ (applyLinearPMap_of_mem (h j.1 j.2)).symm

private lemma isCResolvent_complex_mul {P : ℂ →ₗ.[ℂ] ℂ} {c : ℂ} (hc : c ≠ 0)
    (hdom : ∀ x : ℂ, x ∈ P.domain) (hp : ∀ (x : ℂ) (hx : x ∈ P.domain), P ⟨x, hx⟩ = c * x) :
    IsCResolvent P (ContinuousLinearMap.id ℂ ℂ) (c⁻¹ • ContinuousLinearMap.id ℂ ℂ) :=
  (isCResolvent_def _ _ _).2
    ⟨(linearPMap_ker_eq_bot_iff _).2 fun x hx h0 ↦
        (mul_eq_zero.1 (hp x hx ▸ h0)).resolve_left hc,
      fun x ↦ ⟨hdom _, by rw [hp]; simp [mul_inv_cancel_left₀ hc]⟩⟩

private lemma isOpen_fin1_gt (a : ℝ) : IsOpen {z : Fin 1 → ℂ | a < ‖z 0‖} :=
  isOpen_lt continuous_const (continuous_norm.comp (continuous_apply 0))

private lemma exists_forall_ne_zero_of_isOpen {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) : ∃ z ∈ Ω, ∀ i : Fin n, z i ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen z₀ hz₀
  let z : Fin n → ℂ := fun i ↦ if z₀ i = 0 then ((ε / 2 : ℝ) : ℂ) else z₀ i
  have hdist : dist z z₀ < ε := (dist_pi_lt_iff hε).2 fun i ↦ by
    dsimp [z]; split_ifs with hzi
    · rw [hzi, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · simpa [dist_self] using hε
  exact ⟨z, hsub hdist, fun i ↦ by
    dsimp [z]; split_ifs with hzi; exacts [Complex.ofReal_ne_zero.2 (half_pos hε).ne', hzi]⟩

private lemma isOpen_forall_ne_zero (n : ℕ) : IsOpen {z : Fin n → ℂ | ∀ i : Fin n, z i ≠ 0} := by
  rw [show {z : Fin n → ℂ | ∀ i : Fin n, z i ≠ 0} =
      ⋂ i : Fin n, (fun z : Fin n → ℂ ↦ z i) ⁻¹' {w : ℂ | w ≠ 0} from by ext z; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (continuous_apply i)

private lemma hasZTransformOn_mono_region {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} {Ω U : Set (Fin n → ℂ)}
    {f : (Fin n → ℤ) → X} (hf : HasZTransformOn D Ω f) (hsub : U ⊆ Ω) (hU : U.Nonempty) :
    HasZTransformOn D U f :=
  let hf' := (hasZTransformOn_def D Ω f).1 hf
  (hasZTransformOn_def D U f).2 ⟨hf'.1, hU, fun z hz ↦ hf'.2.2 z (hsub hz)⟩

private lemma hasZTransformOn_congr_on {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    {f g : (Fin n → ℤ) → X} (hf : HasZTransformOn D Ω f) (hfg : ∀ k ∈ D, f k = g k) :
    HasZTransformOn D Ω g :=
  let hf' := (hasZTransformOn_def D Ω f).1 hf
  (hasZTransformOn_def D Ω g).2 ⟨hf'.1, hf'.2.1, fun z hz ↦
    let hfz := (hasZTransformAt_def D f z).1 (hf'.2.2 z hz)
    (hasZTransformAt_def D g z).2 ⟨hfz.1, fun p hp ↦
      (hfz.2 p hp).congr fun k ↦ by rw [hfg k.1 k.2]⟩⟩

private lemma zTransform_congr_on {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Set (Fin n → ℤ)} {f g : (Fin n → ℤ) → X} (hfg : ∀ k ∈ D, f k = g k)
    (z : Fin n → ℂ) : zTransform D f z = zTransform D g z := by
  rw [zTransform_apply, zTransform_apply]; exact tsum_congr fun k ↦ by rw [hfg k.1 k.2]

private lemma hasZTransformOn_zero {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} (hD : D.Nonempty) (hΩ : Ω.Nonempty)
    (hdef : ∀ z ∈ Ω, ∀ k ∈ D, ZPowDefined z (-k)) : HasZTransformOn D Ω (fun _ ↦ (0 : X)) :=
  (hasZTransformOn_def D Ω _).2 ⟨hD, hΩ, fun z hz ↦
    (hasZTransformAt_def D _ z).2 ⟨hdef z hz, fun _ _ ↦ by simp [summable_zero]⟩⟩

private lemma zTransform_zero_fun {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Set (Fin n → ℤ)) (z : Fin n → ℂ) : zTransform D (fun _ ↦ (0 : X)) z = 0 := by
  simp [zTransform_apply]

private lemma hasZTransformOn_finset_sum {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    (hD : D.Nonempty) (hΩ : Ω.Nonempty) (hdef : ∀ z ∈ Ω, ∀ k ∈ D, ZPowDefined z (-k))
    (s : Finset ι) (F : ι → (Fin n → ℤ) → X) (hF : ∀ i ∈ s, HasZTransformOn D Ω (F i)) :
    HasZTransformOn D Ω (fun k ↦ ∑ i ∈ s, F i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hasZTransformOn_zero (X := X) hD hΩ hdef
  | @insert a s ha ih =>
    exact hasZTransformOn_congr_on (hasZTransformOn_linear (1 : ℂ) (1 : ℂ)
      (hF a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)))
      fun k _ ↦ by simp [Finset.sum_insert ha]

private lemma zTransform_finset_sum {ι X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ} {D : Set (Fin n → ℤ)}
    {Ω : Set (Fin n → ℂ)} (hD : D.Nonempty) (hΩ : Ω.Nonempty)
    (hdef : ∀ z ∈ Ω, ∀ k ∈ D, ZPowDefined z (-k)) (s : Finset ι) (F : ι → (Fin n → ℤ) → X)
    (hF : ∀ i ∈ s, HasZTransformOn D Ω (F i)) {z : Fin n → ℂ} (hz : z ∈ Ω) :
    zTransform D (fun k ↦ ∑ i ∈ s, F i k) z = ∑ i ∈ s, zTransform D (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zTransform_zero_fun]
  | @insert a s ha ih =>
    have hFs := hasZTransformOn_finset_sum hD hΩ hdef s F fun i hi ↦
      hF i (Finset.mem_insert_of_mem hi)
    rw [zTransform_congr_on (g := (1 : ℂ) • F a + (1 : ℂ) • fun k ↦ ∑ i ∈ s, F i k)
        (fun k _ ↦ by simp [Finset.sum_insert ha]) z,
      zTransform_linear (1 : ℂ) (1 : ℂ) (hF a (Finset.mem_insert_self a s)) hFs hz, one_smul,
      one_smul, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma forall_ne_zero_of_hasZTransformAt_one {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} {f : (Fin n → ℤ) → X} {z : Fin n → ℂ}
    (h1 : (fun _ : Fin n ↦ (1 : ℤ)) ∈ D) (hz : HasZTransformAt D f z) :
    ∀ i : Fin n, z i ≠ 0 := fun i hzi ↦ by
  have h0 := (zPowDefined_iff z (-(fun _ : Fin n ↦ (1 : ℤ)))).1
    (((hasZTransformAt_def D f z).1 hz).1 _ h1) i hzi
  simp at h0

private lemma hasZTransformOn_single_support {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)}
    (hD : D.Nonempty) (hΩ : Ω.Nonempty) (hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0)
    (k₀ : Fin n → ℤ) (v : X) :
    HasZTransformOn D Ω (fun k ↦ if k = k₀ then v else 0) := by
  classical
  refine (hasZTransformOn_def D Ω _).2 ⟨hD, hΩ, fun z hz ↦
    (hasZTransformAt_def D _ z).2 ⟨fun k _ ↦ zPowDefined_of_ne_zero (hΩ_nz z hz) (-k),
      fun p _ ↦ summable_of_ne_finset_zero (s := if hk : k₀ ∈ D then {⟨k₀, hk⟩} else ∅)
        fun k hk ↦ ?_⟩⟩
  have hne : k.1 ≠ k₀ := fun heq ↦ hk (by
    have hk₀ : k₀ ∈ D := heq ▸ k.2; split_ifs; exact Finset.mem_singleton.2 (Subtype.ext heq))
  simp [hne]

private lemma strongDual_complex_mul (ℓ : StrongDual ℂ ℂ) (c x : ℂ) : ℓ (c * x) = c * ℓ x := by
  simpa only [smul_eq_mul] using map_smul ℓ c x

private lemma hasZTransformOn_fin1_geom_pos {D : Set (Fin 1 → ℤ)} {a : ℝ} (ha : 0 < a)
    {m₀ : ℕ} {c : ℂ} (hc : ‖c‖ ≤ a) (hD_ne : D.Nonempty)
    (hD_pos : ∀ m : ℕ, (fun _ : Fin 1 ↦ ((m + m₀ : ℕ) : ℤ)) ∈ D) :
    HasZTransformOn D {z : Fin 1 → ℂ | a < ‖z 0‖}
      (fun k ↦ if (m₀ : ℤ) ≤ k 0 then c ^ (k 0).toNat else 0) := by
  let e : ℕ → D := fun m ↦ ⟨fun _ ↦ ((m + m₀ : ℕ) : ℤ), hD_pos m⟩
  have he_inj : Function.Injective e := fun _ _ h ↦ by
    have h0 := congr_fun (congrArg Subtype.val h) 0; dsimp [e] at h0; omega
  refine (hasZTransformOn_def D _ _).2 ⟨hD_ne, ⟨fun _ ↦ ((a + 1 : ℝ) : ℂ), by
    change a < ‖((a + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩, fun z hz ↦ ?_⟩
  have hza : a < ‖z 0‖ := hz
  have hz0 : z 0 ≠ 0 := norm_pos_iff.1 (ha.trans hza)
  refine (hasZTransformAt_def D _ z).2
    ⟨fun k _ ↦ zPowDefined_of_ne_zero (fun i ↦ by rw [Subsingleton.elim i 0]; exact hz0) (-k),
      fun p _ ↦ ?_⟩
  have hzero : ∀ k : D, k ∉ Set.range e →
      p (if (m₀ : ℤ) ≤ k.1 0 then c ^ (k.1 0).toNat else 0) * mvNormZPow z (-k.1) = 0 :=
    fun k hk ↦ by
      have hnot : ¬ ((m₀ : ℤ) ≤ k.1 0) := fun hle ↦ hk ⟨(k.1 0 - m₀).toNat,
        Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; dsimp [e]; omega)⟩
      simp [hnot]
  rw [← he_inj.summable_iff hzero]
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg _ _))
    (fun m ↦ ?_) (((summable_geometric_of_lt_one (by positivity)
      ((div_lt_one (ha.trans hza)).2 hza)).mul_left ((a / ‖z 0‖) ^ m₀)).mul_right (p 1))
  dsimp only [Function.comp_apply, e]
  have hm : (m₀ : ℤ) ≤ ((m + m₀ : ℕ) : ℤ) := by omega
  have hp_eq : p (c ^ (m + m₀)) = ‖c‖ ^ (m + m₀) * p 1 := by
    conv_lhs => rw [← mul_one (c ^ (m + m₀)), ← smul_eq_mul, map_smul_eq_mul, norm_pow]
  have hrhs : (a / ‖z 0‖) ^ m₀ * (a / ‖z 0‖) ^ m * p 1 = (a / ‖z 0‖) ^ (m + m₀) * p 1 := by
    rw [← pow_add, add_comm m₀ m]
  simp only [hm, ↓reduceIte, Int.toNat_natCast, hp_eq, mvNormZPow_def, Fin.prod_univ_one,
    Pi.neg_apply, zpow_neg, zpow_natCast, ← div_eq_mul_inv, mul_div_right_comm, ← div_pow]
  rw [hrhs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hc (ha.trans hza).le) _) (apply_nonneg p 1)

private lemma summable_gaussian_int {z : ℂ} (hz : z ≠ 0) :
    Summable fun m : ℤ ↦ Real.exp (-((m : ℝ) ^ 2)) * ‖z‖ ^ (-m) := by
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
  let a : ℝ := max ‖z‖ ‖z‖⁻¹
  have ha_pos : 0 < a := lt_of_lt_of_le hzn_pos (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * a)
  have hN_exp : a * Real.exp (-(N : ℝ)) ≤ 1 / 2 := by
    have h1 : 2 * a ≤ Real.exp (N : ℝ) :=
      hN.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (N : ℝ)))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  have hnat : Summable fun m : ℕ ↦ Real.exp (-((m : ℝ) ^ 2)) * a ^ m := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective (add_left_injective N))
    have hsq : (N : ℝ) * ((m + N : ℕ) : ℝ) ≤ ((m + N : ℕ) : ℝ) ^ 2 := by
      have : (N : ℝ) ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N m
      nlinarith
    calc Real.exp (-(((m + N : ℕ) : ℝ) ^ 2)) * a ^ (m + N)
        ≤ Real.exp (-((N : ℝ) * ((m + N : ℕ) : ℝ))) * a ^ (m + N) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hsq)) (pow_nonneg ha_pos.le _)
      _ = (a * Real.exp (-(N : ℝ))) ^ (m + N) := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_comm]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) ^ (m + N) := pow_le_pow_left₀ (by positivity) hN_exp _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((summable_int_iff_summable_nat_and_neg
      (f := fun m : ℤ ↦ Real.exp (-((m : ℝ) ^ 2)) * a ^ m.natAbs)).2
      ⟨by simpa using hnat, by simpa [Int.cast_neg, neg_sq] using hnat⟩)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    simp only [zpow_neg, zpow_natCast, Int.natAbs_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) m
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    have hmk : m = -(k : ℤ) := by omega
    rw [hmk, neg_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact pow_le_pow_left₀ hzn_pos.le (le_max_left _ _) k

private lemma summable_pi_prod_of_nonneg {n : ℕ} {α : Type*} {g : Fin n → α → ℝ}
    (hnn : ∀ i a, 0 ≤ g i a) (hg : ∀ i, Summable (g i)) :
    Summable fun k : Fin n → α ↦ ∏ i : Fin n, g i (k i) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).summable_iff]
    refine ((hg 0).mul_of_nonneg (ih (fun j ↦ hnn j.succ) (fun j ↦ hg j.succ))
      (fun _ ↦ hnn 0 _) (fun _ ↦ Finset.prod_nonneg fun j _ ↦ hnn j.succ _)).congr fun q ↦ ?_
    simp [Fin.prod_univ_succ]

end PrivateDiffEqHelpers

section RepairedTheoremsAndExamples

section SeqCompleteTheorems

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
  [T2Space X] [SeqCompleteSpace X]

/-- Well-definedness and closed-operator domain membership for the operator convolution
`u(k) = (G *_{(D', D'')} f)(k)` from the supremum series bounds over the torus `torus r`. -/
theorem opDiscreteConv_mem_domain_of_sup_bounds [BarrelledSpace ℂ X] {n : ℕ}
    {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    (hA_closed : ∀ j ∈ D, IsClosed ((A j).graph : Set (X × X))) {r : Fin n → ℝ}
    (hr : ∀ i : Fin n, 0 < r i) {D' D'' : Set (Fin n → ℤ)} {R : (Fin n → ℂ) → (X →L[ℂ] X)}
    (hR_cont : ∀ x : X, ContinuousOn (fun z ↦ R z x) (torus r))
    (hAR_dom : ∀ j ∈ D, ∀ x : X, ∀ z ∈ torus r, R z x ∈ (A j).domain)
    (hAR_cont : ∀ j ∈ D, ∀ x : X, ContinuousOn (fun z ↦ applyLinearPMap (A j) (R z x)) (torus r))
    {f : (Fin n → ℤ) → X} {k : Fin n → ℤ}
    (hii1 : ∀ p : Seminorm ℂ X, Continuous p →
      Summable fun l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'} ↦
        (∏ i : Fin n, r i ^ (k i - l.1 i)) * sSup ((fun w ↦ p (R w (f l.1))) '' torus r))
    (hii2 : ∀ p : Seminorm ℂ X, Continuous p → ∀ j ∈ D,
      Summable fun l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'} ↦
        (∏ i : Fin n, r i ^ (k i - l.1 i)) *
          sSup ((fun w ↦ p (applyLinearPMap (A j) (R w (f l.1)))) '' torus r)) :
    let G := resolventKernel r R hr hR_cont
    (Summable fun l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'} ↦ G (k - l.1) (f l.1)) ∧
      ∀ j ∈ D, opDiscreteConv D' D'' G f k ∈ (A j).domain ∧
        applyLinearPMap (A j) (opDiscreteConv D' D'' G f k) =
          ∑' l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'},
            applyLinearPMap (A j) (G (k - l.1) (f l.1)) := by
  intro G
  have hsum_u : Summable fun l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'} ↦ G (k - l.1) (f l.1) :=
    LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦
      Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg p _) (fun l ↦ by
        have hbdd := (isCompact_torus r).bddAbove_image (hp.comp_continuousOn (hR_cont (f l.1)))
        rw [show G (k - l.1) (f l.1) = resolventKernelVec r R (k - l.1) (f l.1) from
          resolventKernel_apply r R hr hR_cont _ _]
        exact seminorm_resolventKernelVec_le hr (hR_cont (f l.1)) (k - l.1) p hp fun w hw ↦
          le_csSup hbdd ⟨w, hw, rfl⟩) (hii1 p hp)
  refine ⟨hsum_u, fun j hj ↦ ?_⟩
  rw [opDiscreteConv_apply]
  refine applyLinearPMap_tsum_of_isClosed (hA_closed j hj) hsum_u (fun l ↦ by
    rw [show G (k - l.1) (f l.1) = resolventKernelVec r R (k - l.1) (f l.1) from
      resolventKernel_apply r R hr hR_cont _ _]
    exact (seminorm_applyLinearPMap_resolventKernelVec_le (hA_closed j hj) hr (hR_cont (f l.1))
      (hAR_dom j hj (f l.1)) (hAR_cont j hj (f l.1)) (k - l.1) 0 continuous_const
      fun _ _ ↦ le_rfl).1)
    (LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦
      Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg p _) (fun l ↦ by
        have hbdd := (isCompact_torus r).bddAbove_image
          (hp.comp_continuousOn (hAR_cont j hj (f l.1)))
        rw [show G (k - l.1) (f l.1) = resolventKernelVec r R (k - l.1) (f l.1) from
          resolventKernel_apply r R hr hR_cont _ _]
        exact (seminorm_applyLinearPMap_resolventKernelVec_le (hA_closed j hj) hr (hR_cont (f l.1))
          (hAR_dom j hj (f l.1)) (hAR_cont j hj (f l.1)) (k - l.1) p hp fun w hw ↦
          le_csSup hbdd ⟨w, hw, rfl⟩).2) (hii2 p hp j hj))

private lemma moves_core [BarrelledSpace ℂ X] {n : ℕ}
    {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    (hA_closed : ∀ j ∈ D, IsClosed ((A j).graph : Set (X × X))) {C : X →L[ℂ] X}
    {f : (Fin n → ℤ) → X} {Ω : Set (Fin n → ℂ)} {D' D'' : Set (Fin n → ℤ)}
    (hadd : D' + D'' = D'') (hshift_in : ∀ j ∈ D, ∀ k ∈ D'', j + k ∈ D'')
    {R : (Fin n → ℂ) → (X →L[ℂ] X)} (hR_res : ∀ z ∈ Ω, IsCResolvent (pencilOp D A z) C (R z))
    {G : (Fin n → ℤ) → (X →L[ℂ] X)} {AG : (Fin n → ℤ) → (Fin n → ℤ) → (X →L[ℂ] X)}
    (hAG : ∀ j ∈ D, ∀ k ∈ D', ∀ x : X,
      G k x ∈ (A j).domain ∧ applyLinearPMap (A j) (G k x) = AG j k x)
    (hf_zt : HasZTransformOn D'' Ω f) (hG_zt : HasZTransformOn D' Ω G)
    (hAG_zt : ∀ j ∈ D, HasZTransformOn D' Ω (AG j))
    (hrep : ∃ U ⊆ Ω, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, zTransform D' G z = R z)
    (hbdy : ∀ j ∈ D, ∀ k ∈ D'' \ ((fun x ↦ j + x) '' D''), opDiscreteConv D' D'' G f k = 0) :
    ∀ k ∈ D'', ∃ h : ∀ j ∈ D, opDiscreteConv D' D'' G f (k + j) ∈ (A j).domain,
      (∑ j ∈ D.attach, A j.1 ⟨opDiscreteConv D' D'' G f (k + j.1), h j.1 j.2⟩) = C (f k) := by
  obtain ⟨U, hUΩ, hU_open, hU_ne, hU_eq⟩ := hrep
  obtain ⟨z₀, hz₀U, hz₀_nz⟩ := exists_forall_ne_zero_of_isOpen hU_open hU_ne
  let U' : Set (Fin n → ℂ) := U ∩ {z | ∀ i : Fin n, z i ≠ 0}
  have hU'_open : IsOpen U' := hU_open.inter (isOpen_forall_ne_zero n)
  have hU'_ne : U'.Nonempty := ⟨z₀, hz₀U, hz₀_nz⟩
  have hU'_sub : U' ⊆ Ω := Set.inter_subset_left.trans hUΩ
  have hD''_ne : D''.Nonempty := ((hasZTransformOn_def D'' Ω f).1 hf_zt).1
  let u : (Fin n → ℤ) → X := opDiscreteConv D' D'' G f
  have hu_dom_eq : ∀ j ∈ D, ∀ k ∈ D'',
      u k ∈ (A j).domain ∧ applyLinearPMap (A j) (u k) = opDiscreteConv D' D'' (AG j) f k := by
    intro j hj k hk
    have hsum_u := LocallyConvex.summable_of_countable_of_continuous_seminorm
      (hasOpDiscreteConv_of_hasZTransform hG_zt hf_zt ⟨z₀, hUΩ hz₀U, hz₀_nz⟩ k (hadd.symm ▸ hk))
    have hsum_AG := LocallyConvex.summable_of_countable_of_continuous_seminorm
      (hasOpDiscreteConv_of_hasZTransform (hAG_zt j hj) hf_zt ⟨z₀, hUΩ hz₀U, hz₀_nz⟩ k
        (hadd.symm ▸ hk))
    have hts := applyLinearPMap_tsum_of_isClosed (hA_closed j hj) hsum_u
      (fun l ↦ (hAG j hj (k - l.1) l.2.2 (f l.1)).1)
      (hsum_AG.congr fun l ↦ (hAG j hj (k - l.1) l.2.2 (f l.1)).2.symm)
    rw [show u k = ∑' l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'}, G (k - l.1) (f l.1) from
        opDiscreteConv_apply D' D'' G f k, opDiscreteConv_apply]
    exact ⟨hts.1, hts.2.trans (tsum_congr fun l ↦ (hAG j hj (k - l.1) l.2.2 (f l.1)).2)⟩
  have hu_zt : HasZTransformOn D'' U' u := by
    have h1 := hasZTransformOn_opDiscreteConv hG_zt hf_zt; rw [hadd] at h1
    exact hasZTransformOn_mono_region h1 hU'_sub hU'_ne
  have hAu_zt : ∀ j ∈ D, HasZTransformOn D'' U' (fun k ↦ applyLinearPMap (A j) (u k)) :=
    fun j hj ↦ by
      have h1 := hasZTransformOn_opDiscreteConv (hAG_zt j hj) hf_zt; rw [hadd] at h1
      exact hasZTransformOn_congr_on (hasZTransformOn_mono_region h1 hU'_sub hU'_ne)
        fun k hk ↦ (hu_dom_eq j hj k hk).2.symm
  have hshift_zt : ∀ j ∈ D,
      HasZTransformOn D'' U' (fun k ↦ applyLinearPMap (A j) (u (k + j))) := fun j hj ↦
    hasZTransformOn_congr_on (hasZTransformOn_shift j (hshift_in j hj) (hAu_zt j hj)
      fun z hz ↦ zPowDefined_of_ne_zero hz.2 j) fun k _ ↦ by rw [add_comm]
  have hLHS_zt := hasZTransformOn_finset_sum hD''_ne hU'_ne
    (fun z hz k _ ↦ zPowDefined_of_ne_zero hz.2 (-k)) D _ hshift_zt
  have hRHS_zt := hasZTransformOn_clm_comp C (hasZTransformOn_mono_region hf_zt hU'_sub hU'_ne)
  have hzt_eq : ∀ z ∈ U',
      zTransform D'' (fun k ↦ ∑ j ∈ D, applyLinearPMap (A j) (u (k + j))) z =
        zTransform D'' (fun k ↦ C (f k)) z := fun z hz ↦ by
    have hu_val : zTransform D'' u z = R z (zTransform D'' f z) := by
      have hconv := zTransform_opDiscreteConv hG_zt hf_zt (hU'_sub hz)
      rw [hadd] at hconv
      rw [hconv, ← zTransform_eval_of_clm hG_zt (hU'_sub hz), hU_eq z hz.1]
    rw [zTransform_finset_sum hD''_ne hU'_ne
      (fun w hw k _ ↦ zPowDefined_of_ne_zero hw.2 (-k)) D _ hshift_zt hz]
    have hterm : ∀ j ∈ D,
        zTransform D'' (fun k ↦ applyLinearPMap (A j) (u (k + j))) z =
          mvZPow z j • applyLinearPMap (A j) (R z (zTransform D'' f z)) := fun j hj ↦ by
      rw [zTransform_congr_on (g := fun k ↦ applyLinearPMap (A j) (u (j + k)))
          (fun k _ ↦ by rw [add_comm]) z,
        zTransform_shift j (hshift_in j hj) (hAu_zt j hj)
          (fun w hw ↦ zPowDefined_of_ne_zero hw.2 j) hz,
        show (∑' k : ↑(D'' \ ((fun x : Fin n → ℤ ↦ j + x) '' D'')),
            mvZPow z (-k.1) • applyLinearPMap (A j) (u k.1)) = 0 by
          rw [tsum_congr fun k ↦ by rw [show u k.1 = 0 from hbdy j hj k.1 k.2,
            applyLinearPMap_zero_val, smul_zero], tsum_zero],
        sub_zero, ← (zTransform_applyLinearPMap_of_isClosed (hA_closed j hj) hu_zt
          (hAu_zt j hj) (fun k hk ↦ (hu_dom_eq j hj k hk).1) hz).2, hu_val]
    rw [Finset.sum_congr rfl hterm]
    obtain ⟨hdom_R, hPR⟩ := ((isCResolvent_def _ _ _).1 (hR_res z (hU'_sub hz))).2
      (zTransform D'' f z)
    rw [← pencilOp_apply_eq_sum D A z hdom_R, hPR, ← zTransform_clm_comp C hf_zt (hU'_sub hz)]
  have hpt := zTransform_injOn_of_isOpen hU'_open hU'_ne hLHS_zt hRHS_zt hzt_eq
  intro k hk
  have hkj : ∀ j ∈ D, k + j ∈ D'' := fun j hj ↦ by rw [add_comm]; exact hshift_in j hj k hk
  refine ⟨fun j hj ↦ (hu_dom_eq j hj (k + j) (hkj j hj)).1,
    (sum_attach_applyLinearPMap D A (fun j ↦ u (k + j))
      (fun j hj ↦ (hu_dom_eq j hj (k + j) (hkj j hj)).1)).trans (hpt hk)⟩

/-- Sharp repaired existence theorem for the global multidimensional difference equation: in a
barrelled SCLCS `X`, if `R` is the weakly holomorphic `C`-resolvent of `pencilOp D A`,
`G = resolventKernel r R`, `A_j G(k)` is represented by `AG j k ∈ L(X)` on `D'`, the
multidimensional $Z$-transforms of `f`, `G`, and `AG j` exist on `Ω`, and `zTransform D' G = R` on
a nonempty open subset `U ⊆ Ω`, then `u = opDiscreteConv D' Set.univ G f` solves the equation. -/
theorem moves_repaired [BarrelledSpace ℂ X] {n : ℕ}
    {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    (hA_closed : ∀ j ∈ D, IsClosed ((A j).graph : Set (X × X))) {C : X →L[ℂ] X}
    {f : (Fin n → ℤ) → X} {Ω V : Set (Fin n → ℂ)} {r : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i)
    (hrV : torus r ⊆ V) {D' : Set (Fin n → ℤ)} {R : (Fin n → ℂ) → (X →L[ℂ] X)}
    (hR_res : ∀ z ∈ Ω, IsCResolvent (pencilOp D A z) C (R z))
    (hR_hol : ∀ x : X, IsWeaklyHolomorphicOnMV (fun z ↦ R z x) V)
    {G : (Fin n → ℤ) → (X →L[ℂ] X)}
    (hG : G = resolventKernel r R hr fun x ↦
      (continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono hrV)
    {AG : (Fin n → ℤ) → (Fin n → ℤ) → (X →L[ℂ] X)}
    (hAG : ∀ j ∈ D, ∀ k ∈ D', ∀ x : X,
      G k x ∈ (A j).domain ∧ applyLinearPMap (A j) (G k x) = AG j k x)
    (hf_zt : HasZTransformOn Set.univ Ω f) (hG_zt : HasZTransformOn D' Ω G)
    (hAG_zt : ∀ j ∈ D, HasZTransformOn D' Ω (AG j))
    (hrep : ∃ U ⊆ Ω, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, zTransform D' G z = R z) :
    IsDiffEqSol D A C f (opDiscreteConv D' Set.univ G f) := by
  subst hG
  have hadd : D' + (Set.univ : Set (Fin n → ℤ)) = Set.univ := by
    ext k; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨d, hd⟩ := ((hasZTransformOn_def D' Ω _).1 hG_zt).1
    exact ⟨d, hd, k - d, trivial, add_sub_cancel d k⟩
  rw [isDiffEqSol_def]; intro k
  exact moves_core hA_closed hadd (fun _ _ _ _ ↦ trivial) hR_res hAG hf_zt hG_zt hAG_zt hrep
    (fun j _ m hm ↦ (hm.2 ⟨m - j, trivial, add_sub_cancel j m⟩).elim) k trivial

/-- Sharp repaired existence theorem for the initial-value multidimensional difference equation on
`natOrthant n`: under `D ⊆ ℕ₀ⁿ`, `D' ⊆ ℕ₀ⁿ`, `0 ∈ D'`, boundary vanishing of `f`, and the sharp
identification `zTransform D' G = R` on a nonempty open subset `U ⊆ Ω`, the convolution
`u = opDiscreteConv D' (natOrthant n) G f` solves the initial-value problem. -/
theorem moves1_repaired [BarrelledSpace ℂ X] {n : ℕ}
    {D : Finset (Fin n → ℤ)} (hD_sub : (D : Set (Fin n → ℤ)) ⊆ natOrthant n)
    {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    (hA_closed : ∀ j ∈ D, IsClosed ((A j).graph : Set (X × X))) {C : X →L[ℂ] X}
    {f : (Fin n → ℤ) → X} {Ω V : Set (Fin n → ℂ)} {r : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i)
    (hrV : torus r ⊆ V) {D' : Set (Fin n → ℤ)} (hD'_sub : D' ⊆ natOrthant n)
    (h0_D' : (0 : Fin n → ℤ) ∈ D') {R : (Fin n → ℂ) → (X →L[ℂ] X)}
    (hR_res : ∀ z ∈ Ω, IsCResolvent (pencilOp D A z) C (R z))
    (hR_hol : ∀ x : X, IsWeaklyHolomorphicOnMV (fun z ↦ R z x) V)
    {G : (Fin n → ℤ) → (X →L[ℂ] X)}
    (hG : G = resolventKernel r R hr fun x ↦
      (continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono hrV)
    {AG : (Fin n → ℤ) → (Fin n → ℤ) → (X →L[ℂ] X)}
    (hAG : ∀ j ∈ D, ∀ k ∈ D', ∀ x : X,
      G k x ∈ (A j).domain ∧ applyLinearPMap (A j) (G k x) = AG j k x)
    (hf_init : ∀ k ∈ natOrthant n, (∃ j ∈ D, k ∉ (fun x ↦ j + x) '' natOrthant n) → f k = 0)
    (hf_zt : HasZTransformOn (natOrthant n) Ω f) (hG_zt : HasZTransformOn D' Ω G)
    (hAG_zt : ∀ j ∈ D, HasZTransformOn D' Ω (AG j))
    (hrep : ∃ U ⊆ Ω, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, zTransform D' G z = R z) :
    IsDiffEqInitSol D A C f (opDiscreteConv D' (natOrthant n) G f) := by
  subst hG
  let G := resolventKernel r R hr fun x ↦
    (continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono hrV
  have hadd : D' + natOrthant n = natOrthant n := by
    ext k; exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ h ▸ mem_natOrthant.2 fun i ↦
      add_nonneg (mem_natOrthant.1 (hD'_sub ha) i) (mem_natOrthant.1 hb i),
      fun hk ↦ ⟨0, h0_D', k, hk, zero_add k⟩⟩
  have hshift_in : ∀ j ∈ D, ∀ k ∈ natOrthant n, j + k ∈ natOrthant n := fun j hj k hk ↦
    mem_natOrthant.2 fun i ↦ add_nonneg (mem_natOrthant.1 (hD_sub hj) i) (mem_natOrthant.1 hk i)
  have hbdy : ∀ j ∈ D, ∀ k ∈ natOrthant n \ ((fun x ↦ j + x) '' natOrthant n),
      opDiscreteConv D' (natOrthant n) G f k = 0 := fun j hj k hk ↦ by
    rw [opDiscreteConv_apply, tsum_congr fun l ↦ ?_, tsum_zero]
    have hl_not : l.1 ∉ (fun x ↦ j + x) '' natOrthant n := by
      rintro ⟨x, hx, hxl⟩
      exact hk.2 ⟨x + (k - l.1), mem_natOrthant.2 fun i ↦
        add_nonneg (mem_natOrthant.1 hx i) (mem_natOrthant.1 (hD'_sub l.2.2) i), by
        dsimp only at hxl ⊢; rw [← add_assoc, hxl, add_sub_cancel]⟩
    rw [hf_init l.1 l.2.1 ⟨j, hj, hl_not⟩, map_zero]
  exact (isDiffEqInitSol_def D A C f _).2
    ⟨moves_core hA_closed hadd hshift_in hR_res hAG hf_zt hG_zt hAG_zt hrep hbdy, hf_init⟩

private lemma iniq_core {n : ℕ} {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    (hA_closed : ∀ j ∈ D, IsClosed ((A j).graph : Set (X × X))) {D'' : Set (Fin n → ℤ)}
    (h1_D'' : (fun _ : Fin n ↦ (1 : ℤ)) ∈ D'') (hshift_in : ∀ j ∈ D, ∀ k ∈ D'', j + k ∈ D'')
    {C : X →L[ℂ] X} {f u₁ u₂ : (Fin n → ℤ) → X} {Ω : Set (Fin n → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hinj : ∀ z ∈ Ω, (pencilOp D A z).ker = ⊥)
    (hu₁_zt : HasZTransformOn D'' Ω u₁) (hu₂_zt : HasZTransformOn D'' Ω u₂)
    (hAu₁ : ∀ j ∈ D, (∀ k ∈ D'', u₁ k ∈ (A j).domain) ∧
      HasZTransformOn D'' Ω (fun k ↦ applyLinearPMap (A j) (u₁ k)))
    (hAu₂ : ∀ j ∈ D, (∀ k ∈ D'', u₂ k ∈ (A j).domain) ∧
      HasZTransformOn D'' Ω (fun k ↦ applyLinearPMap (A j) (u₂ k)))
    (hsol₁ : ∀ k ∈ D'', ∃ h : ∀ j ∈ D, u₁ (k + j) ∈ (A j).domain,
      (∑ j ∈ D.attach, A j.1 ⟨u₁ (k + j.1), h j.1 j.2⟩) = C (f k))
    (hsol₂ : ∀ k ∈ D'', ∃ h : ∀ j ∈ D, u₂ (k + j) ∈ (A j).domain,
      (∑ j ∈ D.attach, A j.1 ⟨u₂ (k + j.1), h j.1 j.2⟩) = C (f k))
    (hinit : ∀ j ∈ D, ∀ k ∈ D'' \ ((fun x ↦ j + x) '' D''), u₁ k = u₂ k) :
    ∀ k ∈ D'', u₁ k = u₂ k := by
  have hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0 := fun z hz ↦
    forall_ne_zero_of_hasZTransformAt_one h1_D''
      (((hasZTransformOn_def D'' Ω u₁).1 hu₁_zt).2.2 z hz)
  let u : (Fin n → ℤ) → X := u₁ - u₂
  have hu_zt : HasZTransformOn D'' Ω u :=
    hasZTransformOn_congr_on (hasZTransformOn_linear (1 : ℂ) (-1 : ℂ) hu₁_zt hu₂_zt) fun k _ ↦ by
      simp [u, sub_eq_add_neg]
  have hAu_dom : ∀ j ∈ D, ∀ k ∈ D'', u k ∈ (A j).domain := fun j hj k hk ↦
    (A j).domain.sub_mem ((hAu₁ j hj).1 k hk) ((hAu₂ j hj).1 k hk)
  have hAu_zt : ∀ j ∈ D, HasZTransformOn D'' Ω (fun k ↦ applyLinearPMap (A j) (u k)) := fun j hj ↦
    hasZTransformOn_congr_on
      (hasZTransformOn_linear (1 : ℂ) (-1 : ℂ) (hAu₁ j hj).2 (hAu₂ j hj).2) fun k hk ↦ by
        have h1 := (hAu₁ j hj).1 k hk; have h2 := (hAu₂ j hj).1 k hk
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, one_smul, neg_smul, one_smul,
          ← sub_eq_add_neg, applyLinearPMap_of_mem h1, applyLinearPMap_of_mem h2,
          applyLinearPMap_of_mem (hAu_dom j hj k hk)]
        exact ((A j).map_sub ⟨u₁ k, h1⟩ ⟨u₂ k, h2⟩).symm
  have hdiff_eq : ∀ k ∈ D'', ∑ j ∈ D, applyLinearPMap (A j) (u (k + j)) = 0 := fun k hk ↦ by
    obtain ⟨h1, heq1⟩ := hsol₁ k hk; obtain ⟨h2, heq2⟩ := hsol₂ k hk
    rw [sum_attach_applyLinearPMap D A (fun j ↦ u₁ (k + j)) h1] at heq1
    rw [sum_attach_applyLinearPMap D A (fun j ↦ u₂ (k + j)) h2] at heq2
    have hsub : (∑ j ∈ D, applyLinearPMap (A j) (u (k + j))) =
        (∑ j ∈ D, applyLinearPMap (A j) (u₁ (k + j))) -
          ∑ j ∈ D, applyLinearPMap (A j) (u₂ (k + j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show u (k + j) = u₁ (k + j) - u₂ (k + j) from rfl,
        applyLinearPMap_of_mem ((A j).domain.sub_mem (h1 j hj) (h2 j hj)),
        applyLinearPMap_of_mem (h1 j hj), applyLinearPMap_of_mem (h2 j hj)]
      exact (A j).map_sub ⟨u₁ (k + j), h1 j hj⟩ ⟨u₂ (k + j), h2 j hj⟩
    rw [hsub, heq1, heq2, sub_self]
  have hshift_zt : ∀ j ∈ D, HasZTransformOn D'' Ω (fun k ↦ applyLinearPMap (A j) (u (k + j))) :=
    fun j hj ↦ hasZTransformOn_congr_on (hasZTransformOn_shift j (hshift_in j hj) (hAu_zt j hj)
      fun z hz ↦ zPowDefined_of_ne_zero (hΩ_nz z hz) j) fun k _ ↦ by rw [add_comm]
  have hzt_zero : ∀ z ∈ Ω, zTransform D'' u z = 0 := fun z hz ↦ by
    have hdom_z : zTransform D'' u z ∈ (pencilOp D A z).domain :=
      mem_pencilOp_domain_iff.2 fun j hj ↦
        (zTransform_applyLinearPMap_of_isClosed (hA_closed j hj) hu_zt (hAu_zt j hj)
          (hAu_dom j hj) hz).1
    refine (linearPMap_ker_eq_bot_iff _).1 (hinj z hz) _ hdom_z ?_
    rw [pencilOp_apply_eq_sum]
    have hterm : ∀ j ∈ D, mvZPow z j • applyLinearPMap (A j) (zTransform D'' u z) =
        zTransform D'' (fun k ↦ applyLinearPMap (A j) (u (k + j))) z := fun j hj ↦ by
      symm
      rw [zTransform_congr_on (g := fun k ↦ applyLinearPMap (A j) (u (j + k)))
          (fun k _ ↦ by rw [add_comm]) z,
        zTransform_shift j (hshift_in j hj) (hAu_zt j hj)
          (fun w hw ↦ zPowDefined_of_ne_zero (hΩ_nz w hw) j) hz,
        show (∑' k : ↑(D'' \ ((fun x : Fin n → ℤ ↦ j + x) '' D'')),
            mvZPow z (-k.1) • applyLinearPMap (A j) (u k.1)) = 0 by
          rw [tsum_congr fun k ↦ by rw [show u k.1 = 0 from sub_eq_zero.2 (hinit j hj k.1 k.2),
            applyLinearPMap_zero_val, smul_zero], tsum_zero],
        sub_zero, ← (zTransform_applyLinearPMap_of_isClosed (hA_closed j hj) hu_zt
          (hAu_zt j hj) (hAu_dom j hj) hz).2]
    rw [Finset.sum_congr rfl hterm,
      ← zTransform_finset_sum ⟨_, h1_D''⟩ hΩ_ne
        (fun w hw k _ ↦ zPowDefined_of_ne_zero (hΩ_nz w hw) (-k)) D _ hshift_zt hz,
      zTransform_congr_on hdiff_eq z]; simp [zTransform_apply]
  intro k hk
  exact sub_eq_zero.1 (zTransform_eq_zero_of_isOpen hΩ_open hΩ_ne hu_zt hzt_zero k hk)

/-- Sharp repaired uniqueness theorem: solutions to the global difference equation in the
fixed-domain space `uniqDiffEqOn D A Ω` are unique when `A_j` is closed and `pencilOp D A z` is
injective on open nonempty `Ω`. -/
theorem iniq_repaired {n : ℕ} {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    (hA_closed : ∀ j ∈ D, IsClosed ((A j).graph : Set (X × X))) {C : X →L[ℂ] X}
    {f u₁ u₂ : (Fin n → ℤ) → X} {Ω : Set (Fin n → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hinj : ∀ z ∈ Ω, (pencilOp D A z).ker = ⊥)
    (hu₁ : u₁ ∈ uniqDiffEqOn D A Ω) (hu₂ : u₂ ∈ uniqDiffEqOn D A Ω)
    (hsol₁ : IsDiffEqSol D A C f u₁) (hsol₂ : IsDiffEqSol D A C f u₂) : u₁ = u₂ := by
  obtain ⟨hu₁_zt, hAu₁⟩ := mem_uniqDiffEqOn_iff.1 hu₁
  obtain ⟨hu₂_zt, hAu₂⟩ := mem_uniqDiffEqOn_iff.1 hu₂
  ext k
  exact iniq_core hA_closed trivial (fun _ _ _ _ ↦ trivial) hΩ_open hΩ_ne hinj hu₁_zt hu₂_zt
    (fun j hj ↦ ⟨fun m _ ↦ (hAu₁ j hj).1 m, (hAu₁ j hj).2⟩)
    (fun j hj ↦ ⟨fun m _ ↦ (hAu₂ j hj).1 m, (hAu₂ j hj).2⟩)
    (fun m _ ↦ (isDiffEqSol_def D A C f u₁).1 hsol₁ m)
    (fun m _ ↦ (isDiffEqSol_def D A C f u₂).1 hsol₂ m)
    (fun j _ m hm ↦ (hm.2 ⟨m - j, trivial, add_sub_cancel j m⟩).elim) k trivial

/-- Initial-value uniqueness theorem on `natOrthant n`: if `D ⊆ ℕ₀ⁿ`, `A_j` is closed,
`pencilOp D A z` is injective on open nonempty `Ω`, and `u₁, u₂ ∈ uniqDiffEqInitOn D A Ω` solve
the difference equation on `ℕ₀ⁿ` and agree on `⋃_{j ∈ D} [ℕ₀ⁿ \ (j + ℕ₀ⁿ)]`, then `u₁ = u₂` on
`ℕ₀ⁿ`. -/
theorem iniq_init_repaired {n : ℕ}
    {D : Finset (Fin n → ℤ)} (hD_sub : (D : Set (Fin n → ℤ)) ⊆ natOrthant n)
    {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    (hA_closed : ∀ j ∈ D, IsClosed ((A j).graph : Set (X × X))) {C : X →L[ℂ] X}
    {f u₁ u₂ : (Fin n → ℤ) → X} {Ω : Set (Fin n → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hinj : ∀ z ∈ Ω, (pencilOp D A z).ker = ⊥)
    (hu₁ : u₁ ∈ uniqDiffEqInitOn D A Ω) (hu₂ : u₂ ∈ uniqDiffEqInitOn D A Ω)
    (hsol₁ : ∀ k ∈ natOrthant n, ∃ h : ∀ j ∈ D, u₁ (k + j) ∈ (A j).domain,
      (∑ j ∈ D.attach, A j.1 ⟨u₁ (k + j.1), h j.1 j.2⟩) = C (f k))
    (hsol₂ : ∀ k ∈ natOrthant n, ∃ h : ∀ j ∈ D, u₂ (k + j) ∈ (A j).domain,
      (∑ j ∈ D.attach, A j.1 ⟨u₂ (k + j.1), h j.1 j.2⟩) = C (f k))
    (hinit : ∀ k ∈ natOrthant n, (∃ j ∈ D, k ∉ (fun x ↦ j + x) '' natOrthant n) → u₁ k = u₂ k) :
    ∀ k ∈ natOrthant n, u₁ k = u₂ k := by
  obtain ⟨hu₁_zt, hAu₁⟩ := mem_uniqDiffEqInitOn_iff.1 hu₁
  obtain ⟨hu₂_zt, hAu₂⟩ := mem_uniqDiffEqInitOn_iff.1 hu₂
  exact iniq_core hA_closed (mem_natOrthant.2 fun _ ↦ zero_le_one)
    (fun j hj k hk ↦ mem_natOrthant.2 fun i ↦ add_nonneg (mem_natOrthant.1 (hD_sub hj) i)
      (mem_natOrthant.1 hk i))
    hΩ_open hΩ_ne hinj hu₁_zt hu₂_zt hAu₁ hAu₂ hsol₁ hsol₂
    fun j hj k hk ↦ hinit k hk.1 ⟨j, hj, hk.2⟩

/-- Two-dimensional uniqueness application for a closed operator `A` having no eigenvalues in
`Metric.ball (0 : ℂ) δ` (`δ > 0`): uniqueness via `iniq_repaired` holds on
`Ω = {z : Fin 2 → ℂ | r₁ < ‖z 0‖ ∧ r₂ < ‖z 1‖}` (for `0 < r₁, r₂` with `δ⁻¹ ≤ r₁` and
`δ⁻¹ ≤ r₁ * r₂`) for both `D = {(1, 0), (0, 0)}` and `D = {(1, 1), (0, 0)}`. -/
theorem example_njas {A : X →ₗ.[ℂ] X} (hA : IsClosed (A.graph : Set (X × X))) {δ : ℝ} (hδ : 0 < δ)
    (hno_eig : ∀ μ ∈ Metric.ball (0 : ℂ) δ, ∀ (x : X) (hx : x ∈ A.domain),
      A ⟨x, hx⟩ = μ • x → x = 0)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h₁ : δ⁻¹ ≤ r₁) (h₂ : δ⁻¹ ≤ r₁ * r₂)
    (f : (Fin 2 → ℤ) → X) :
    let Ω : Set (Fin 2 → ℂ) := {z : Fin 2 → ℂ | r₁ < ‖z 0‖ ∧ r₂ < ‖z 1‖}
    let Amap : (Fin 2 → ℤ) → (X →ₗ.[ℂ] X) :=
      fun j ↦ if j = 0 then (-(LinearMap.id : X →ₗ[ℂ] X)).toPMap ⊤ else A
    let D₁ : Finset (Fin 2 → ℤ) := {![(1 : ℤ), 0], 0}
    let D₂ : Finset (Fin 2 → ℤ) := {![(1 : ℤ), 1], 0}
    (∀ u₁ u₂, u₁ ∈ uniqDiffEqOn D₁ Amap Ω → u₂ ∈ uniqDiffEqOn D₁ Amap Ω →
      IsDiffEqSol D₁ Amap (ContinuousLinearMap.id ℂ X) f u₁ →
      IsDiffEqSol D₁ Amap (ContinuousLinearMap.id ℂ X) f u₂ → u₁ = u₂) ∧
    (∀ u₁ u₂, u₁ ∈ uniqDiffEqOn D₂ Amap Ω → u₂ ∈ uniqDiffEqOn D₂ Amap Ω →
      IsDiffEqSol D₂ Amap (ContinuousLinearMap.id ℂ X) f u₁ →
      IsDiffEqSol D₂ Amap (ContinuousLinearMap.id ℂ X) f u₂ → u₁ = u₂) := by
  intro Ω Amap D₁ D₂
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply 0))).inter
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply 1)))
  have hΩ_ne : Ω.Nonempty := ⟨![((r₁ + 1 : ℝ) : ℂ), ((r₂ + 1 : ℝ) : ℂ)], by
    simp only [Ω, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ r₁ + 1),
      Real.norm_of_nonneg (by linarith : 0 ≤ r₂ + 1)]
    exact ⟨by linarith, by linarith⟩⟩
  have hclosed : ∀ j : Fin 2 → ℤ, IsClosed ((Amap j).graph : Set (X × X)) := fun j ↦ by
    dsimp only [Amap]; split_ifs
    · exact isClosed_graph_toPMap_top (-(ContinuousLinearMap.id ℂ X))
    · exact hA
  have hker_of : ∀ (j₀ : Fin 2 → ℤ) (hj₀ : j₀ ≠ 0), (∀ z ∈ Ω, δ⁻¹ < ‖mvZPow z j₀‖) →
      ∀ z ∈ Ω, (pencilOp ({j₀, 0} : Finset (Fin 2 → ℤ)) Amap z).ker = ⊥ := by
    intro j₀ hj₀ hbd z hz
    refine (linearPMap_ker_eq_bot_iff _).2 fun x hx h0 ↦ ?_
    rw [pencilOp_apply_eq_sum, Finset.sum_pair hj₀] at h0
    have hxA : x ∈ A.domain := by
      have hm := mem_pencilOp_domain_iff.1 hx j₀ (by simp); simpa [Amap, hj₀] using hm
    simp only [Amap, hj₀, ↓reduceIte, mvZPow_zero_right, one_smul, applyLinearPMap_of_mem hxA,
      applyLinearPMap_toPMap_top, LinearMap.neg_apply, LinearMap.id_apply] at h0
    have hpos : 0 < ‖mvZPow z j₀‖ := (inv_pos.2 hδ).trans (hbd z hz)
    have hAx : A ⟨x, hxA⟩ = (mvZPow z j₀)⁻¹ • x := by
      have heq : mvZPow z j₀ • A ⟨x, hxA⟩ = x :=
        eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
      calc A ⟨x, hxA⟩ = (mvZPow z j₀)⁻¹ • (mvZPow z j₀ • A ⟨x, hxA⟩) :=
            (inv_smul_smul₀ (norm_pos_iff.1 hpos) _).symm
        _ = (mvZPow z j₀)⁻¹ • x := by rw [heq]
    exact hno_eig _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_comm₀ hpos hδ).2 (hbd z hz)) x hxA hAx
  have hne1 : (![(1 : ℤ), 0] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num at this
  have hne2 : (![(1 : ℤ), 1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by have := congr_fun h 0; norm_num at this
  refine ⟨fun u₁ u₂ hu₁ hu₂ hs₁ hs₂ ↦ iniq_repaired (fun j _ ↦ hclosed j) hΩ_open hΩ_ne
      (hker_of ![1, 0] hne1 fun z hz ↦ by
        simp only [mvZPow_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, zpow_one, zpow_zero, mul_one]; exact h₁.trans_lt hz.1)
      hu₁ hu₂ hs₁ hs₂,
    fun u₁ u₂ hu₁ hu₂ hs₁ hs₂ ↦ iniq_repaired (fun j _ ↦ hclosed j) hΩ_open hΩ_ne
      (hker_of ![1, 1] hne2 fun z hz ↦ by
        simp only [mvZPow_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, zpow_one, norm_mul]
        exact h₂.trans_lt (mul_lt_mul'' hz.1 hz.2 hr₁.le hr₂.le))
      hu₁ hu₂ hs₁ hs₂⟩

end SeqCompleteTheorems

/-- Non-vacuity witness for `moves_repaired` on the nontrivial difference equation
`u(k + 1) - u(k) = δ₀(k)` in `X = ℂ` with `D = {0, 1}`, `D' = ℕ₀`, `r = 2`,
`Ω = {3/2 < |z|}`, and `R(z) = (z - 1)⁻¹ I`. -/
theorem moves_repaired_nonvacuous :
    let D : Finset (Fin 1 → ℤ) := {0, fun _ ↦ (1 : ℤ)}
    let A : (Fin 1 → ℤ) → (ℂ →ₗ.[ℂ] ℂ) := fun j ↦
      if j = 0 then (-(LinearMap.id : ℂ →ₗ[ℂ] ℂ)).toPMap ⊤
      else (LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let C : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
    let D' : Set (Fin 1 → ℤ) := natOrthant 1
    let r : Fin 1 → ℝ := fun _ ↦ (2 : ℝ)
    let Ω : Set (Fin 1 → ℂ) := {z : Fin 1 → ℂ | 3 / 2 < ‖z 0‖}
    let f : (Fin 1 → ℤ) → ℂ := fun k ↦ if k = 0 then (1 : ℂ) else 0
    let R : (Fin 1 → ℂ) → (ℂ →L[ℂ] ℂ) := fun z ↦ (z 0 - 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ
    ∃ hR_hol : ∀ x : ℂ, IsWeaklyHolomorphicOnMV (fun z ↦ R z x) Ω,
      ∃ hrΩ : torus r ⊆ Ω, IsDiffEqSol D A C f
        (opDiscreteConv D' Set.univ (resolventKernel r R (fun _ ↦ two_pos) fun x ↦
          (continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono hrΩ) f) := by
  intro D A C D' r Ω f R
  have hne01 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ (1 : ℤ) := fun h ↦ by
    have h0 := congr_fun h 0; norm_num at h0
  have hΩ_open : IsOpen Ω := isOpen_fin1_gt (3 / 2)
  have hrΩ : torus r ⊆ Ω := fun z hz ↦ by
    have h0 : ‖z 0‖ = 2 := mem_torus.1 hz 0; change (3 / 2 : ℝ) < ‖z 0‖; linarith
  have hsub1_ne : ∀ z ∈ Ω, z 0 - 1 ≠ 0 := fun z hz h0 ↦ by
    have h1 : (3 / 2 : ℝ) < ‖z 0‖ := hz; rw [sub_eq_zero.1 h0, norm_one] at h1; linarith
  have hΩ_ne : Ω.Nonempty := ⟨fun _ ↦ 2, by simp [Ω]; norm_num⟩
  have hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin 1, z i ≠ 0 := fun z hz i ↦ by
    rw [Subsingleton.elim i 0]; have h1 : (3 / 2 : ℝ) < ‖z 0‖ := hz
    exact norm_pos_iff.1 (by linarith)
  have hR_hol : ∀ x : ℂ, IsWeaklyHolomorphicOnMV (fun z ↦ R z x) Ω := fun x ↦
    (isWeaklyHolomorphicOnMV_def _ _).2 ⟨hΩ_open, fun ℓ ↦ by
      rw [show (fun z : Fin 1 → ℂ ↦ ℓ (R z x)) = fun z ↦ (z 0 - 1)⁻¹ * ℓ x from
        funext fun z ↦ by simp [R, strongDual_complex_mul]]
      exact (DifferentiableOn.fun_inv ((differentiable_apply 0).differentiableOn.sub
        (differentiableOn_const 1)) hsub1_ne).mul (differentiableOn_const _)⟩
  refine ⟨hR_hol, hrΩ, ?_⟩
  let g : (Fin 1 → ℤ) → ℂ := fun k ↦ if 1 ≤ k 0 then (1 : ℂ) else 0
  have hg_zt0 : HasZTransformOn D' {z : Fin 1 → ℂ | 1 < ‖z 0‖} g := by
    simpa [g] using hasZTransformOn_fin1_geom_pos (D := D') (a := 1) (m₀ := 1) (c := 1)
      one_pos (by simp) ⟨0, mem_natOrthant.2 fun _ ↦ le_rfl⟩
      (fun _ ↦ mem_natOrthant.2 fun _ ↦ by omega)
  have hg_zt : HasZTransformOn D' Ω g := hasZTransformOn_mono_region hg_zt0
    (fun z hz ↦ by have : (3 / 2 : ℝ) < ‖z 0‖ := hz; change (1 : ℝ) < ‖z 0‖; linarith) hΩ_ne
  let ePos : ℕ → natOrthant 1 := fun m ↦ ⟨fun _ ↦ ((m + 1 : ℕ) : ℤ), mem_natOrthant.2 fun _ ↦ by
    omega⟩
  have hg_val : ∀ z ∈ Ω, zTransform D' g z = (z 0 - 1)⁻¹ := fun z hz ↦ by
    have hq : ‖(z 0)⁻¹‖ < 1 := by
      have h1 : (1 : ℝ) < ‖z 0‖ := by have : (3 / 2 : ℝ) < ‖z 0‖ := hz; linarith
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1
    have he_inj : Function.Injective ePos := fun _ _ h ↦ by
      have h0 := congr_fun (congrArg Subtype.val h) 0; dsimp [ePos] at h0; omega
    have hzero : ∀ k : natOrthant 1, k ∉ Set.range ePos → mvZPow z (-k.1) • g k.1 = 0 :=
      fun k hk ↦ by
        have hnot : ¬ (1 ≤ k.1 0) := fun hle ↦ hk ⟨(k.1 0 - 1).toNat,
          Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; dsimp [ePos]; omega)⟩
        simp [g, hnot]
    have heq : ((fun k : natOrthant 1 ↦ mvZPow z (-k.1) • g k.1) ∘ ePos) =
        fun m : ℕ ↦ (z 0)⁻¹ * (z 0)⁻¹ ^ m := funext fun m ↦ by
      dsimp only [Function.comp_apply, ePos]
      have hm1 : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
      simp only [g, hm1, ↓reduceIte, smul_eq_mul, mul_one, mvZPow_def, Fin.prod_univ_one,
        Pi.neg_apply, zpow_neg, zpow_natCast, pow_succ, mul_inv]; ring
    rw [zTransform_apply,
      ((he_inj.hasSum_iff hzero).1 (heq ▸ (hasSum_geometric_of_norm_lt_one hq).mul_left _)).tsum_eq]
    have hz0 : z 0 ≠ 0 := hΩ_nz z hz 0
    have h1sub : 1 - (z 0)⁻¹ ≠ 0 := sub_ne_zero.2 fun h ↦ hsub1_ne z hz (by
      rw [inv_eq_one.1 h.symm, sub_self])
    field_simp [hz0, h1sub, hsub1_ne z hz]
  let G := resolventKernel r R (fun _ ↦ two_pos) fun x ↦
    (continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono hrΩ
  have hG_eq : ∀ k ∈ D', G k = g k • ContinuousLinearMap.id ℂ ℂ := fun k hk ↦ by
    ext
    rw [show G k 1 = resolventKernelVec r R k 1 from resolventKernel_apply r R _ _ _ _,
      resolventKernelVec_apply, show (g k • ContinuousLinearMap.id ℂ ℂ) 1 = g k by simp,
      inversion_zTransform (fun _ ↦ two_pos) hrΩ hg_zt k hk]
    congr 1; rw [iteratedCircleIntegral_def, iteratedCircleIntegral_def]
    have hS : (Set.pi Set.univ fun i : Fin 1 ↦ Metric.sphere ((0 : Fin 1 → ℂ) i) |r i|) =
        torus r := by ext z; simp [r]
    refine iteratedCircleIntegralAt_congr 0 r ?_ fun z hz ↦ by simp [R, hg_val z (hrΩ (hS ▸ hz))]
    rw [hS]
    exact (continuousOn_finsetProd Finset.univ fun i _ ↦
      (continuous_apply i).continuousOn.zpow₀ (k i - 1) fun z hz ↦
        Or.inl (hΩ_nz z (hrΩ hz) i)).fun_smul
      ((continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol 1)).mono hrΩ)
  have hG_zt : HasZTransformOn D' Ω G := by
    have hg' := (hasZTransformOn_def D' Ω g).1 hg_zt
    refine (hasZTransformOn_def D' Ω G).2 ⟨hg'.1, hg'.2.1, fun z hz ↦ ?_⟩
    have hgz := (hasZTransformAt_def D' g z).1 (hg'.2.2 z hz)
    refine (hasZTransformAt_def D' G z).2 ⟨hgz.1, fun p _ ↦ ?_⟩
    refine ((hgz.2 (normSeminorm ℂ ℂ) continuous_norm).mul_left
      (p (ContinuousLinearMap.id ℂ ℂ))).congr fun k ↦ ?_
    rw [hG_eq k.1 k.2, map_smul_eq_mul]
    simp only [coe_normSeminorm]
    ring
  let AG : (Fin 1 → ℤ) → (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ) := fun j k ↦
    if j = 0 then (-1 : ℂ) • G k else G k
  refine moves_repaired (D := D) (A := A) (C := C) (f := f) (Ω := Ω) (V := Ω) (r := r)
    (D' := D') (R := R) (G := G) (AG := AG)
    (fun j _ ↦ by
      dsimp only [A]; split_ifs
      · exact isClosed_graph_toPMap_top (-(ContinuousLinearMap.id ℂ ℂ))
      · exact isClosed_graph_toPMap_top (ContinuousLinearMap.id ℂ ℂ))
    (fun _ ↦ two_pos) hrΩ
    (fun z hz ↦ isCResolvent_complex_mul (P := pencilOp D A z) (hsub1_ne z hz)
      (fun _ ↦ mem_pencilOp_domain_iff.2 fun j _ ↦ by
        dsimp only [A]; split_ifs <;> exact Submodule.mem_top)
      (fun x hx ↦ by
        rw [pencilOp_apply_eq_sum, Finset.sum_pair hne01]
        simp [A, hne01.symm, applyLinearPMap_toPMap_top, mvZPow_def]; ring))
    hR_hol rfl
    (fun j _ k _ x ↦ by dsimp only [A, AG]; split_ifs <;> simp [applyLinearPMap_toPMap_top])
    (hasZTransformOn_single_support ⟨0, trivial⟩ hΩ_ne hΩ_nz 0 1) hG_zt
    (fun j _ ↦ by
      dsimp only [AG]; split_ifs
      · exact hasZTransformOn_congr_on (hasZTransformOn_linear (-1 : ℂ) (0 : ℂ) hG_zt hG_zt)
          fun _ _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, zero_smul, Pi.zero_apply, add_zero]
      · exact hG_zt)
    ⟨Ω, Subset.rfl, hΩ_open, hΩ_ne, fun z hz ↦ by
      ext
      rw [zTransform_eval_of_clm hG_zt hz 1,
        zTransform_congr_on (g := g) (fun k hk ↦ by rw [hG_eq k hk]; simp) z, hg_val z hz]
      simp [R]⟩

/-- Non-commuting witness for `moves_repaired` on `X = Fin 2 → ℂ` with `n = 1`, `D = {0}`,
`A 0 = diag(1, 2)`, `C = swap`, `R z = diag(1, 2)⁻¹ ∘ swap`, `D' = {0}`, `r = 1`,
`Ω = {1/2 < ‖z 0‖}`, and `f = δ₀ • (1, 1)`. Demonstrates that `moves_repaired` accepts
non-commuting `C` and `A 0` (`R 1 (A 0 (0, 1)) ≠ C (0, 1)`). -/
theorem moves_repaired_noncomm_witness :
    let diag12 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun x i ↦ if i = 0 then x 0 else 2 * x 1
        map_add' := fun x y ↦ funext fun i ↦ by fin_cases i <;> simp [mul_add]
        map_smul' := fun c x ↦ funext fun i ↦ by fin_cases i <;> simp; ring
        cont := continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_apply 0
          · exact continuous_const.mul (continuous_apply 1) }
    let diag12Inv : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun x i ↦ if i = 0 then x 0 else (2 : ℂ)⁻¹ * x 1
        map_add' := fun x y ↦ funext fun i ↦ by fin_cases i <;> simp [mul_add]
        map_smul' := fun c x ↦ funext fun i ↦ by fin_cases i <;> simp; ring
        cont := continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_apply 0
          · exact continuous_const.mul (continuous_apply 1) }
    let swap : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun x i ↦ if i = 0 then x 1 else x 0
        map_add' := fun x y ↦ funext fun i ↦ by fin_cases i <;> simp
        map_smul' := fun c x ↦ funext fun i ↦ by fin_cases i <;> simp
        cont := continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_apply 1
          · exact continuous_apply 0 }
    let D : Finset (Fin 1 → ℤ) := {0}
    let A : (Fin 1 → ℤ) → ((Fin 2 → ℂ) →ₗ.[ℂ] (Fin 2 → ℂ)) :=
      fun _ ↦ diag12.toLinearMap.toPMap ⊤
    let C : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := swap
    let D' : Set (Fin 1 → ℤ) := {0}
    let r : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    let Ω : Set (Fin 1 → ℂ) := {z : Fin 1 → ℂ | 1 / 2 < ‖z 0‖}
    let f : (Fin 1 → ℤ) → (Fin 2 → ℂ) := fun k ↦ if k = 0 then (fun _ ↦ (1 : ℂ)) else 0
    let R : (Fin 1 → ℂ) → ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) := fun _ ↦ diag12Inv.comp swap
    R (fun _ ↦ 1) (A 0 ⟨![0, 1], trivial⟩) ≠ C ![0, 1] ∧
    ∃ hR_hol : ∀ x : Fin 2 → ℂ, IsWeaklyHolomorphicOnMV (fun z ↦ R z x) Ω,
      ∃ hrΩ : torus r ⊆ Ω, IsDiffEqSol D A C f
        (opDiscreteConv D' Set.univ (resolventKernel r R (fun _ ↦ one_pos) fun x ↦
          (continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono hrΩ) f) := by
  intro diag12 diag12Inv swap D A C D' r Ω f R
  refine ⟨?_, ?_⟩
  · intro h
    have hA0 : A 0 ⟨![0, 1], trivial⟩ = diag12 ![0, 1] := rfl
    have h0 := congr_fun h 0
    rw [hA0] at h0
    have hlhs : R (fun _ ↦ 1) (diag12 ![0, 1]) 0 = 2 := by
      simp [R, diag12, diag12Inv, swap]
    have hrhs : C ![0, 1] 0 = 1 := by
      simp [C, swap]
    rw [hlhs, hrhs] at h0
    norm_num at h0
  have hΩ_open : IsOpen Ω := isOpen_fin1_gt (1 / 2)
  have hΩ_ne : Ω.Nonempty := ⟨fun _ ↦ 1, by simp [Ω]; norm_num⟩
  have hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin 1, z i ≠ 0 := fun z hz i ↦ by
    rw [Subsingleton.elim i 0]; have h1 : (1 / 2 : ℝ) < ‖z 0‖ := hz
    exact norm_pos_iff.1 (by linarith)
  have hrΩ : torus r ⊆ Ω := fun z hz ↦ by
    have h0 : ‖z 0‖ = 1 := mem_torus.1 hz 0; change (1 / 2 : ℝ) < ‖z 0‖; linarith
  have hR_hol : ∀ x : Fin 2 → ℂ, IsWeaklyHolomorphicOnMV (fun z ↦ R z x) Ω := fun x ↦
    (isWeaklyHolomorphicOnMV_def _ _).2 ⟨hΩ_open, fun _ ↦ by
      dsimp only [R]; exact differentiableOn_const _⟩
  refine ⟨hR_hol, hrΩ, ?_⟩
  have hzt_sing : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
      (g : (Fin 1 → ℤ) → E), HasZTransformOn D' Ω g := fun g ↦
    (hasZTransformOn_def D' Ω g).2 ⟨⟨0, rfl⟩, hΩ_ne, fun z hz ↦
      (hasZTransformAt_def D' g z).2 ⟨fun k _ ↦ zPowDefined_of_ne_zero (hΩ_nz z hz) (-k),
        fun _ _ ↦ Summable.of_finite⟩⟩
  have hzt_val_sing : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
      (g : (Fin 1 → ℤ) → E) (z : Fin 1 → ℂ), zTransform D' g z = g 0 := fun g z ↦ by
    rw [zTransform_apply, tsum_eq_single (⟨0, rfl⟩ : D') fun k hk ↦
      absurd (Subtype.ext (Set.mem_singleton_iff.1 k.2)) hk]
    simp [mvZPow_def]
  let G := resolventKernel r R (fun _ ↦ one_pos) fun x ↦
    (continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono hrΩ
  have hG0 : G 0 = diag12Inv.comp swap := by
    ext x i
    have h1 : G 0 x = diag12Inv (swap x) := by
      have hinv := inversion_zTransform (fun _ ↦ one_pos) hrΩ
        (hzt_sing (fun _ ↦ diag12Inv (swap x))) 0 rfl
      rw [show G 0 x = resolventKernelVec r R 0 x from resolventKernel_apply r R _ _ _ _,
        resolventKernelVec_apply, hinv]
      congr 1; rw [iteratedCircleIntegral_def, iteratedCircleIntegral_def]
      have hS : (Set.pi Set.univ fun i : Fin 1 ↦ Metric.sphere ((0 : Fin 1 → ℂ) i) |r i|) =
          torus r := by ext z; simp [r]
      refine iteratedCircleIntegralAt_congr 0 r ?_ fun z _ ↦ by
        rw [hzt_val_sing]; rfl
      rw [hS]
      exact (continuousOn_finsetProd Finset.univ fun j _ ↦
        (continuous_apply j).continuousOn.zpow₀ ((0 : Fin 1 → ℤ) j - 1) fun z hz ↦
          Or.inl (hΩ_nz z (hrΩ hz) j)).fun_smul
        ((continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono hrΩ)
    exact congr_fun h1 i
  let AG : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) :=
    fun _ k ↦ diag12.comp (G k)
  refine moves_repaired (D := D) (A := A) (C := C) (f := f) (Ω := Ω) (V := Ω) (r := r)
    (D' := D') (R := R) (G := G) (AG := AG)
    (fun _ _ ↦ isClosed_graph_toPMap_top diag12) (fun _ ↦ one_pos) hrΩ
    (fun z _ ↦ (isCResolvent_def _ _ _).2
      ⟨(linearPMap_ker_eq_bot_iff _).2 fun x hx h0 ↦ by
        rw [pencilOp_apply_eq_sum, Finset.sum_singleton] at h0
        simp only [A, applyLinearPMap_toPMap_top, mvZPow_def, Pi.zero_apply, zpow_zero,
          Finset.prod_const_one, one_smul] at h0
        ext i; fin_cases i
        · simpa [diag12] using congr_fun h0 0
        · simpa [diag12] using congr_fun h0 1,
      fun x ↦ ⟨mem_pencilOp_domain_iff.2 fun _ _ ↦ Submodule.mem_top, by
        rw [pencilOp_apply_eq_sum, Finset.sum_singleton]
        simp only [A, applyLinearPMap_toPMap_top, mvZPow_def, Pi.zero_apply, zpow_zero,
          Finset.prod_const_one, one_smul]
        ext i; fin_cases i <;> simp [R, C, diag12, diag12Inv, swap]⟩⟩)
    hR_hol rfl
    (fun _ _ _ _ x ↦ ⟨Submodule.mem_top, by simp [A, AG, applyLinearPMap_toPMap_top]⟩)
    (hasZTransformOn_single_support ⟨0, trivial⟩ hΩ_ne hΩ_nz 0 (fun _ ↦ 1))
    (hzt_sing G) (fun j _ ↦ hzt_sing (AG j))
    ⟨Ω, Subset.rfl, hΩ_open, hΩ_ne, fun z _ ↦ by rw [hzt_val_sing, hG0]⟩

/-- Sharp repair of the vector-space structure: for a fixed nonempty domain `Ω` with no zero
coordinates, `uniqDiffEqOn D A Ω` is a `ℂ`-submodule of `(Fin n → ℤ) → X`. -/
def uniqDiffEqOn_submodule {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] {n : ℕ}
    (D : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)) (Ω : Set (Fin n → ℂ))
    (hΩ_ne : Ω.Nonempty) (hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0) :
    Submodule ℂ ((Fin n → ℤ) → X) where
  carrier := uniqDiffEqOn D A Ω
  zero_mem' := by
    rw [mem_uniqDiffEqOn_iff]
    have hz0 := hasZTransformOn_zero (X := X) (D := Set.univ) ⟨0, trivial⟩ hΩ_ne fun z hz k _ ↦
      zPowDefined_of_ne_zero (hΩ_nz z hz) (-k)
    exact ⟨hz0, fun j _ ↦ ⟨fun _ ↦ (A j).domain.zero_mem,
      hasZTransformOn_congr_on hz0 fun _ _ ↦ (applyLinearPMap_zero_val (A j)).symm⟩⟩
  add_mem' := fun {u v} hu hv ↦ by
    rw [mem_uniqDiffEqOn_iff] at hu hv ⊢
    refine ⟨hasZTransformOn_congr_on (hasZTransformOn_linear (1 : ℂ) (1 : ℂ) hu.1 hv.1)
      fun k _ ↦ by simp, fun j hj ↦ ⟨fun k ↦ (A j).domain.add_mem ((hu.2 j hj).1 k)
        ((hv.2 j hj).1 k), hasZTransformOn_congr_on
          (hasZTransformOn_linear (1 : ℂ) (1 : ℂ) (hu.2 j hj).2 (hv.2 j hj).2) fun k _ ↦ ?_⟩⟩
    have h1 := (hu.2 j hj).1 k; have h2 := (hv.2 j hj).1 k
    simp only [Pi.add_apply, one_smul]
    rw [applyLinearPMap_of_mem h1, applyLinearPMap_of_mem h2,
      applyLinearPMap_of_mem ((A j).domain.add_mem h1 h2)]
    exact ((A j).map_add ⟨u k, h1⟩ ⟨v k, h2⟩).symm
  smul_mem' := fun c {u} hu ↦ by
    rw [mem_uniqDiffEqOn_iff] at hu ⊢
    refine ⟨hasZTransformOn_congr_on (hasZTransformOn_linear c (0 : ℂ) hu.1 hu.1)
      fun k _ ↦ by simp, fun j hj ↦ ⟨fun k ↦ (A j).domain.smul_mem c ((hu.2 j hj).1 k),
        hasZTransformOn_congr_on
          (hasZTransformOn_linear c (0 : ℂ) (hu.2 j hj).2 (hu.2 j hj).2) fun k _ ↦ ?_⟩⟩
    have h1 := (hu.2 j hj).1 k
    simp only [Pi.add_apply, Pi.smul_apply, zero_smul, Pi.zero_apply, add_zero]
    rw [applyLinearPMap_of_mem h1, applyLinearPMap_of_mem ((A j).domain.smul_mem c h1)]
    exact ((A j).map_smul c ⟨u k, h1⟩).symm

@[simp]
theorem coe_uniqDiffEqOn_submodule {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)) (Ω : Set (Fin n → ℂ))
    (hΩ_ne : Ω.Nonempty) (hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0) :
    (uniqDiffEqOn_submodule D A Ω hΩ_ne hΩ_nz : Set ((Fin n → ℤ) → X)) = uniqDiffEqOn D A Ω := by
  rfl

/-- Gaussian forcing: `f(k) = exp(-∑ i, kᵢ²) • x` has a convergent multidimensional $Z$-transform
on all of `(ℂ \ {0})ⁿ`. -/
theorem hasZTransformOn_gaussian {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (x : X) :
    HasZTransformOn Set.univ {z : Fin n → ℂ | ∀ i : Fin n, z i ≠ 0}
      (fun k : Fin n → ℤ ↦ Complex.exp (-(∑ i : Fin n, ((k i : ℝ) ^ 2 : ℂ))) • x) := by
  refine (hasZTransformOn_def Set.univ _ _).2
    ⟨⟨0, trivial⟩, ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero⟩, fun z hz ↦
      (hasZTransformAt_def Set.univ _ z).2 ⟨fun k _ ↦ zPowDefined_of_ne_zero hz (-k),
        fun p _ ↦ ?_⟩⟩
  have hpi := summable_pi_prod_of_nonneg (g := fun i (m : ℤ) ↦ Real.exp (-((m : ℝ) ^ 2)) *
      ‖z i‖ ^ (-m)) (fun _ _ ↦ by positivity) (fun i ↦ summable_gaussian_int (hz i))
  refine ((hpi.mul_right (p x)).comp_injective
    (Subtype.val_injective (p := (· ∈ Set.univ)))).congr fun k ↦ ?_
  change (∏ i : Fin n, Real.exp (-((k.1 i : ℝ) ^ 2)) * ‖z i‖ ^ (-k.1 i)) * p x = _
  have hre_sum : (-(∑ i : Fin n, ((k.1 i : ℝ) ^ 2 : ℂ))).re = -(∑ i : Fin n, (k.1 i : ℝ) ^ 2) := by
    simp only [Complex.neg_re, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [map_smul_eq_mul, mvNormZPow_def, Complex.norm_exp, hre_sum,
    ← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_mul_distrib]
  simp only [Pi.neg_apply]; ring

end RepairedTheoremsAndExamples

end Papers.arxiv_2602_13381
