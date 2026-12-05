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

public import Papers.arxiv_2602_13381.OperatorKernels
public import Papers.arxiv_2602_13381.Inversion
public import Papers.arxiv_2602_13381.Transforms

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Counterexamples for Multidimensional Linear Difference Equations (`arXiv:2602.13381`, Sec. 4.1)

Formalizes the literal counterexamples for Section 4.1 (`subs2`) of Marko Kostic's paper in
`namespace Papers.arxiv_2602_13381` under standard Lean axioms: `moves_counterexample`,
`moves1_counterexample`, `uniqDiffEq_not_add_closed_counterexample`,
`iniq_existence_counterexample`, `iniq_uniqueness_counterexample`, and
`example_zan_annulus_counterexample`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section PrivateDiffEqCounterexampleHelpers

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

private lemma isOpen_fin1_annulus (a b : ℝ) : IsOpen {z : Fin 1 → ℂ | a < ‖z 0‖ ∧ ‖z 0‖ < b} :=
  (isOpen_fin1_gt a).inter (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const)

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

private lemma forall_ne_zero_of_hasZTransformAt_one {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} {f : (Fin n → ℤ) → X} {z : Fin n → ℂ}
    (h1 : (fun _ : Fin n ↦ (1 : ℤ)) ∈ D) (hz : HasZTransformAt D f z) :
    ∀ i : Fin n, z i ≠ 0 := fun i hzi ↦ by
  have h0 := (zPowDefined_iff z (-(fun _ : Fin n ↦ (1 : ℤ)))).1
    (((hasZTransformAt_def D f z).1 hz).1 _ h1) i hzi
  simp at h0

private lemma resolventKernelVec_fin1_complex {r : ℝ} (hr : 0 < r)
    (R : (Fin 1 → ℂ) → (ℂ →L[ℂ] ℂ)) (k : Fin 1 → ℤ) (x : ℂ)
    (hcont : ContinuousOn (fun w : ℂ ↦ w ^ (k 0 - 1) * R (fun _ ↦ w) x) (Metric.sphere 0 r)) :
    resolventKernelVec (fun _ : Fin 1 ↦ r) R k x =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ w in C(0, r), w ^ (k 0 - 1) * R (fun _ ↦ w) x := by
  rw [resolventKernelVec_apply, pow_one, iteratedCircleIntegral_succ, smul_eq_mul]
  congr 1
  have hfun : (fun ζ₀ : ℂ ↦ iteratedCircleIntegral (Fin.tail fun _ : Fin 1 ↦ r)
        (fun ζ' ↦ (∏ i : Fin 1, (Fin.cons ζ₀ ζ' : Fin 1 → ℂ) i ^ (k i - 1)) •
          R (Fin.cons ζ₀ ζ') x)) =
      fun w : ℂ ↦ w ^ (k 0 - 1) * R (fun _ ↦ w) x := funext fun w ↦ by
    rw [iteratedCircleIntegral_zero, Fin.prod_univ_one, Fin.cons_zero, smul_eq_mul,
      show (Fin.cons w Fin.elim0 : Fin 1 → ℂ) = fun _ ↦ w from funext fun i ↦ by fin_cases i; rfl]
  rw [hfun]
  have hcont' : ContinuousOn (fun w : ℂ ↦ w ^ (k 0 - 1) * R (fun _ ↦ w) x)
      (Metric.sphere 0 |r|) := by rwa [abs_of_pos hr]
  simpa using LocallyConvex.map_lcsContourIntegral_circleMap_of_seqComplete hcont'
    (ContinuousLinearMap.id ℂ ℂ)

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

private lemma hasZTransformOn_fin1_geom_neg {m₀ : ℕ} (v : ℂ) :
    HasZTransformOn Set.univ {z : Fin 1 → ℂ | 0 < ‖z 0‖ ∧ ‖z 0‖ < 1}
      (fun k ↦ if k 0 ≤ -(m₀ : ℤ) then v else 0) := by
  let e : ℕ → (Set.univ : Set (Fin 1 → ℤ)) := fun m ↦ ⟨fun _ ↦ -((m + m₀ : ℕ) : ℤ), trivial⟩
  have he_inj : Function.Injective e := fun _ _ h ↦ by
    have h0 := congr_fun (congrArg Subtype.val h) 0; dsimp [e] at h0; omega
  refine (hasZTransformOn_def Set.univ _ _).2 ⟨⟨0, trivial⟩,
    ⟨fun _ ↦ (1 / 2 : ℂ), by simp; norm_num⟩, fun z hz ↦ ?_⟩
  refine (hasZTransformAt_def Set.univ _ z).2
    ⟨fun k _ ↦ zPowDefined_of_ne_zero (fun i ↦ by
        rw [Subsingleton.elim i 0]; exact norm_pos_iff.1 hz.1) (-k), fun p _ ↦ ?_⟩
  have hzero : ∀ k : (Set.univ : Set (Fin 1 → ℤ)), k ∉ Set.range e →
      p (if k.1 0 ≤ -(m₀ : ℤ) then v else 0) * mvNormZPow z (-k.1) = 0 := fun k hk ↦ by
    have hnot : ¬ (k.1 0 ≤ -(m₀ : ℤ)) := fun hle ↦ hk ⟨(-(k.1 0) - m₀).toNat,
      Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; dsimp [e]; omega)⟩
    simp [hnot]
  rw [← he_inj.summable_iff hzero]
  refine (((summable_geometric_of_lt_one (norm_nonneg _) hz.2).mul_right (‖z 0‖ ^ m₀)).mul_left
    (p v)).congr fun m ↦ ?_
  dsimp only [Function.comp_apply, e]
  have hm : -((m + m₀ : ℕ) : ℤ) ≤ -(m₀ : ℤ) := by omega
  simp only [hm, ↓reduceIte, mvNormZPow_def, Fin.prod_univ_one, Pi.neg_apply, neg_neg,
    zpow_natCast, pow_add]

end PrivateDiffEqCounterexampleHelpers

section LiteralCounterexamples

/-- Counterexample refuting the literal statement of the global difference-equation existence
theorem: on `X = ℂ`, `n = 1`, `D = {0}`, `A 0 = I`, `C = I`, `D' = {1}`, `r = 1`,
`Ω = {1/2 < |z| < 2}`, `f = δ₀`, `R(z) = I`, all standing and local hypotheses hold, yet
`u = G *_{(D', ℤ)} f ≡ 0` fails to solve the difference equation at `k = 0`. -/
theorem moves_counterexample :
    let D : Finset (Fin 1 → ℤ) := {0}
    let A : (Fin 1 → ℤ) → (ℂ →ₗ.[ℂ] ℂ) := fun _ ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let C : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
    let D' : Set (Fin 1 → ℤ) := {fun _ ↦ (1 : ℤ)}
    let r : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    let Ω : Set (Fin 1 → ℂ) := {z : Fin 1 → ℂ | 1 / 2 < ‖z 0‖ ∧ ‖z 0‖ < 2}
    let f : (Fin 1 → ℤ) → ℂ := fun k ↦ if k = 0 then (1 : ℂ) else 0
    let R : (Fin 1 → ℂ) → (ℂ →L[ℂ] ℂ) := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    let G : (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ) :=
      resolventKernel r R (fun _ ↦ one_pos) (fun _ ↦ continuousOn_const)
    D.Nonempty ∧ (∀ j ∈ D, IsClosed ((A j).graph : Set (ℂ × ℂ))) ∧
      IsOpen Ω ∧ torus r ⊆ Ω ∧ D'.Nonempty ∧
      (∀ z ∈ Ω, IsCResolvent (pencilOp D A z) C (R z)) ∧
      (∀ x : ℂ, IsWeaklyHolomorphicOnMV (fun z ↦ R z x) Ω) ∧
      (∀ (k : Fin 1 → ℤ) (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun l : {l : Fin 1 → ℤ // l ∈ Set.univ ∧ k - l ∈ D'} ↦
          (∏ i : Fin 1, r i ^ (k i - l.1 i)) * sSup ((fun w ↦ p (R w (f l.1))) '' torus r)) ∧
      (∀ (k : Fin 1 → ℤ) (p : Seminorm ℂ ℂ), Continuous p → ∀ j' ∈ D,
        Summable fun l : {l : Fin 1 → ℤ // l ∈ Set.univ ∧ k - l ∈ D'} ↦
          (∏ i : Fin 1, r i ^ (k i - l.1 i)) *
            sSup ((fun w ↦ p (applyLinearPMap (A j') (R w (f l.1)))) '' torus r)) ∧
      HasZTransformOn Set.univ Ω f ∧ HasZTransformOn D' Ω G ∧
      (∀ j ∈ D, (∀ k ∈ D', ∀ x : ℂ, G k x ∈ (A j).domain ∧
          applyLinearPMap (A j) (G k x) = G k x) ∧
        HasZTransformOn D' Ω G) ∧
      ¬ IsDiffEqSol D A C f (opDiscreteConv D' Set.univ G f) := by
  intro D A C D' r Ω f R G
  have hΩ_open : IsOpen Ω := isOpen_fin1_annulus (1 / 2) 2
  have htorus : torus r ⊆ Ω := fun z hz ↦ by
    have h0 : ‖z 0‖ = 1 := mem_torus.1 hz 0; exact ⟨by linarith, by linarith⟩
  have hΩ_ne : Ω.Nonempty := ⟨fun _ ↦ 1, by simp [Ω]; norm_num⟩
  have hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin 1, z i ≠ 0 := fun z hz i ↦ by
    rw [Subsingleton.elim i 0]; exact norm_pos_iff.1 (by linarith [hz.1])
  have hG1 : G (fun _ ↦ 1) = 0 := by
    ext
    rw [show G (fun _ ↦ 1) 1 = resolventKernelVec r R (fun _ ↦ 1) 1 from
        resolventKernel_apply r R _ _ _ _,
      resolventKernelVec_fin1_complex one_pos R (fun _ ↦ 1) 1
        (by simpa [R] using continuousOn_const)]
    have hci : (∮ _ in C(0, (1 : ℝ)), (1 : ℂ)) = 0 := by
      simpa using circleIntegral.integral_sub_zpow_of_ne (by norm_num : (0 : ℤ) ≠ -1) 0 0 1
    simp [R, hci]
  have hfin_idx : ∀ k : Fin 1 → ℤ, Finite {l : Fin 1 → ℤ // l ∈ Set.univ ∧ k - l ∈ D'} :=
    fun k ↦ by
      have _ : Subsingleton {l : Fin 1 → ℤ // l ∈ Set.univ ∧ k - l ∈ D'} := ⟨fun a b ↦
        Subtype.ext (sub_right_injective (a.2.2.trans b.2.2.symm))⟩
      infer_instance
  have hG_zt : HasZTransformOn D' Ω G :=
    (hasZTransformOn_def D' Ω G).2 ⟨⟨fun _ ↦ 1, rfl⟩, hΩ_ne, fun z hz ↦
      (hasZTransformAt_def D' G z).2 ⟨fun k _ ↦ zPowDefined_of_ne_zero (hΩ_nz z hz) (-k),
        fun _ _ ↦ Summable.of_finite⟩⟩
  refine ⟨⟨0, Finset.mem_singleton_self 0⟩,
    fun _ _ ↦ isClosed_graph_toPMap_top (ContinuousLinearMap.id ℂ ℂ),
    hΩ_open, htorus, ⟨fun _ ↦ 1, rfl⟩, ?_,
    fun _ ↦ (isWeaklyHolomorphicOnMV_def _ _).2 ⟨hΩ_open, fun _ ↦ by simp [R]⟩,
    fun k _ _ ↦ by have _ := hfin_idx k; exact Summable.of_finite,
    fun k _ _ _ _ ↦ by have _ := hfin_idx k; exact Summable.of_finite,
    hasZTransformOn_single_support ⟨0, trivial⟩ hΩ_ne hΩ_nz 0 1, hG_zt,
    fun _ _ ↦ ⟨fun _ _ x ↦ ⟨Submodule.mem_top, applyLinearPMap_toPMap_top _ _⟩, hG_zt⟩, ?_⟩
  · intro z _
    simpa [R] using isCResolvent_complex_mul (P := pencilOp D A z) one_ne_zero
      (fun _ ↦ mem_pencilOp_domain_iff.2 fun _ _ ↦ Submodule.mem_top)
      (fun x hx ↦ by rw [pencilOp_apply_eq_sum]; simp [D, A, applyLinearPMap_toPMap_top])
  · intro hsol
    obtain ⟨hdom, heq⟩ := (isDiffEqSol_def D A C f _).1 hsol 0
    have hu0 : opDiscreteConv D' Set.univ G f 0 = 0 := by
      rw [opDiscreteConv_apply]
      have hterm : ∀ l : {l : Fin 1 → ℤ // l ∈ Set.univ ∧ 0 - l ∈ D'}, G (0 - l.1) (f l.1) = 0 :=
        fun l ↦ by rw [show 0 - l.1 = fun _ ↦ (1 : ℤ) from l.2.2, hG1]; rfl
      rw [tsum_congr hterm, tsum_zero]
    rw [sum_attach_applyLinearPMap D A (fun j ↦ opDiscreteConv D' Set.univ G f (0 + j)) hdom] at heq
    simp only [D, A, C, Finset.sum_singleton, add_zero, applyLinearPMap_toPMap_top,
      LinearMap.id_apply, ContinuousLinearMap.id_apply, f, ↓reduceIte] at heq
    rw [hu0] at heq; exact zero_ne_one heq

/-- Counterexample refuting the literal statement of the initial-value difference-equation
existence theorem: on `X = ℂ`, `n = 1`, `D = {0, 1}`, `A 0 = 2 I`, `A 1 = I`, `C = I`, `D' = ℕ₀`,
`r = 1`, `Ω = {1/2 < |z| < 3/2}`, `f = δ₁`, and `R(z) = (2 + z)⁻¹ I`, all standing and local
hypotheses hold (with `G(0) = (1/2) I` and `G(k) = 0` for `k ≥ 1`), yet `u = G *_{(ℕ₀, ℕ₀)} f`
fails the initial-value equation at `k = 0`. -/
theorem moves1_counterexample :
    let D : Finset (Fin 1 → ℤ) := {0, fun _ ↦ (1 : ℤ)}
    let A : (Fin 1 → ℤ) → (ℂ →ₗ.[ℂ] ℂ) := fun j ↦
      if j = 0 then ((2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).toPMap ⊤
      else (LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let C : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
    let D' : Set (Fin 1 → ℤ) := natOrthant 1
    let r : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    let Ω : Set (Fin 1 → ℂ) := {z : Fin 1 → ℂ | 1 / 2 < ‖z 0‖ ∧ ‖z 0‖ < 3 / 2}
    let f : (Fin 1 → ℤ) → ℂ := fun k ↦ if k = (fun _ ↦ (1 : ℤ)) then (1 : ℂ) else 0
    let R : (Fin 1 → ℂ) → (ℂ →L[ℂ] ℂ) := fun z ↦ (2 + z 0)⁻¹ • ContinuousLinearMap.id ℂ ℂ
    ∃ hR_cont : ∀ x : ℂ, ContinuousOn (fun z ↦ R z x) (torus r),
      let G : (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ) := resolventKernel r R (fun _ ↦ one_pos) hR_cont
      (D : Set (Fin 1 → ℤ)) ⊆ natOrthant 1 ∧ (∀ j ∈ D, IsClosed ((A j).graph : Set (ℂ × ℂ))) ∧
      (0 : Fin 1 → ℤ) ∈ D' ∧ D' ⊆ natOrthant 1 ∧ IsOpen Ω ∧ torus r ⊆ Ω ∧
      (∀ k ∈ natOrthant 1, (∃ j ∈ D, k ∉ (fun x ↦ j + x) '' natOrthant 1) → f k = 0) ∧
      (∀ z ∈ Ω, IsCResolvent (pencilOp D A z) C (R z)) ∧
      (∀ x : ℂ, IsWeaklyHolomorphicOnMV (fun z ↦ R z x) Ω) ∧
      (∀ (k : Fin 1 → ℤ), k ∈ natOrthant 1 → ∀ (p : Seminorm ℂ ℂ), Continuous p →
        Summable fun l : {l : Fin 1 → ℤ // l ∈ natOrthant 1 ∧ k - l ∈ D'} ↦
          (∏ i : Fin 1, r i ^ (k i - l.1 i)) * sSup ((fun w ↦ p (R w (f l.1))) '' torus r)) ∧
      (∀ (k : Fin 1 → ℤ), k ∈ natOrthant 1 → ∀ (p : Seminorm ℂ ℂ), Continuous p → ∀ j' ∈ D,
        Summable fun l : {l : Fin 1 → ℤ // l ∈ natOrthant 1 ∧ k - l ∈ D'} ↦
          (∏ i : Fin 1, r i ^ (k i - l.1 i)) *
            sSup ((fun w ↦ p (applyLinearPMap (A j') (R w (f l.1)))) '' torus r)) ∧
      G 0 = ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ) ∧ (∀ k ∈ natOrthant 1, k ≠ 0 → G k = 0) ∧
      HasZTransformOn (natOrthant 1) Ω f ∧ HasZTransformOn D' Ω G ∧
      (∀ j ∈ D, ∃ AGj : (Fin 1 → ℤ) → (ℂ →L[ℂ] ℂ),
        (∀ k ∈ D', ∀ x : ℂ, G k x ∈ (A j).domain ∧ applyLinearPMap (A j) (G k x) = AGj k x) ∧
        HasZTransformOn D' Ω AGj) ∧
      ¬ IsDiffEqInitSol D A C f (opDiscreteConv D' (natOrthant 1) G f) := by
  intro D A C D' r Ω f R
  have h2add_ne : ∀ w : ℂ, ‖w‖ < 2 → (2 : ℂ) + w ≠ 0 := fun w hw h0 ↦ by
    have : w = -2 := by linear_combination h0
    rw [this, norm_neg, Complex.norm_ofNat] at hw; linarith
  have hΩ_open : IsOpen Ω := isOpen_fin1_annulus (1 / 2) (3 / 2)
  have htorus : torus r ⊆ Ω := fun z hz ↦ by
    have h0 : ‖z 0‖ = 1 := mem_torus.1 hz 0; exact ⟨by linarith, by linarith⟩
  have hΩ_ne : Ω.Nonempty := ⟨fun _ ↦ 1, by simp [Ω]; norm_num⟩
  have hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin 1, z i ≠ 0 := fun z hz i ↦ by
    rw [Subsingleton.elim i 0]; exact norm_pos_iff.1 (by linarith [hz.1])
  have hR_hol : ∀ x : ℂ, IsWeaklyHolomorphicOnMV (fun z ↦ R z x) Ω := fun x ↦
    (isWeaklyHolomorphicOnMV_def _ _).2 ⟨hΩ_open, fun ℓ ↦ by
      rw [show (fun z : Fin 1 → ℂ ↦ ℓ (R z x)) = fun z ↦ (2 + z 0)⁻¹ * ℓ x from
        funext fun z ↦ by simp [R, strongDual_complex_mul]]
      exact (DifferentiableOn.fun_inv ((differentiableOn_const (2 : ℂ)).add
        (differentiable_apply 0).differentiableOn) fun z hz ↦
          h2add_ne (z 0) (by linarith [hz.2])).mul (differentiableOn_const _)⟩
  let hR_cont : ∀ x : ℂ, ContinuousOn (fun z ↦ R z x) (torus r) := fun x ↦
    (continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono htorus
  refine ⟨hR_cont, ?_⟩
  intro G
  have hne01 : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ (1 : ℤ)) := fun h ↦ by
    have h0 := congr_fun h 0; norm_num at h0
  have hinv2_cont : ContinuousOn (fun w : ℂ ↦ (2 + w)⁻¹) (Metric.closedBall 0 1) :=
    (continuous_const.add continuous_id).continuousOn.inv₀ fun w hw ↦ h2add_ne w (by
      have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      linarith)
  have hinv2_diff : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ ∅,
      DifferentiableAt ℂ (fun u : ℂ ↦ (2 + u)⁻¹) w := fun w hw ↦
    ((differentiableAt_const (2 : ℂ)).add differentiableAt_id).inv (h2add_ne w (by
      have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw.1
      linarith))
  have hG0 : G 0 = (2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ := by
    ext
    have hcont_sp : ContinuousOn (fun w : ℂ ↦ w ^ ((0 : Fin 1 → ℤ) 0 - 1) * R (fun _ ↦ w) 1)
        (Metric.sphere 0 1) := by
      rw [show (fun w : ℂ ↦ w ^ ((0 : Fin 1 → ℤ) 0 - 1) * R (fun _ ↦ w) 1) =
          fun w ↦ w ^ (-1 : ℤ) * (2 + w)⁻¹ from funext fun w ↦ by simp [R]]
      exact (continuousOn_id.zpow₀ (-1) fun w hw ↦ Or.inl (norm_pos_iff.1 (by
        have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
        change 0 < ‖w‖; linarith))).mul (hinv2_cont.mono Metric.sphere_subset_closedBall)
    rw [show G 0 1 = resolventKernelVec r R 0 1 from resolventKernel_apply r R _ _ _ _,
      resolventKernelVec_fin1_complex one_pos R 0 1 hcont_sp,
      show (fun w : ℂ ↦ w ^ ((0 : Fin 1 → ℤ) 0 - 1) * R (fun _ ↦ w) 1) =
        fun w ↦ (w - 0)⁻¹ • (2 + w)⁻¹ from funext fun w ↦ by simp [R],
      Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        Set.countable_empty (Metric.mem_ball_self one_pos) hinv2_cont hinv2_diff,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero), one_mul]
    simp
  have hGk_zero : ∀ k ∈ natOrthant 1, k ≠ 0 → G k = 0 := fun k hk hkne ↦ by
    have hk_pos : 1 ≤ k 0 := by
      have hnn := mem_natOrthant.1 hk 0
      have hne0 : k 0 ≠ 0 := fun h0 ↦ hkne (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
      omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k 0 - 1 by omega)
    ext
    have hrew : (fun w : ℂ ↦ w ^ (k 0 - 1) * R (fun _ ↦ w) 1) =
        fun w ↦ w ^ m * (2 + w)⁻¹ := funext fun w ↦ by simp [R, hm, zpow_natCast]
    have hcont_cb : ContinuousOn (fun w : ℂ ↦ w ^ (k 0 - 1) * R (fun _ ↦ w) 1)
        (Metric.closedBall 0 1) := by
      rw [hrew]; exact (continuous_pow m).continuousOn.mul hinv2_cont
    rw [show G k 1 = resolventKernelVec r R k 1 from resolventKernel_apply r R _ _ _ _,
      resolventKernelVec_fin1_complex one_pos R k 1 (hcont_cb.mono Metric.sphere_subset_closedBall),
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable one_pos.le
        Set.countable_empty hcont_cb fun w hw ↦ by
          rw [hrew]; exact (differentiableAt_id.pow m).mul (hinv2_diff w hw),
      mul_zero]
    rfl
  have hfin_conv : ∀ k ∈ natOrthant 1,
      Finite {l : Fin 1 → ℤ // l ∈ natOrthant 1 ∧ k - l ∈ D'} := fun k hk ↦ by
    let φ : {l : Fin 1 → ℤ // l ∈ natOrthant 1 ∧ k - l ∈ D'} → Fin ((k 0).toNat + 1) :=
      fun l ↦ ⟨(l.1 0).toNat, by
        have hl0 := mem_natOrthant.1 l.2.1 0; have hkl := mem_natOrthant.1 l.2.2 0
        simp only [Pi.sub_apply] at hkl; have hk0 := mem_natOrthant.1 hk 0; omega⟩
    refine Finite.of_injective φ fun a b hab ↦ Subtype.ext (funext fun i ↦ ?_)
    rw [Subsingleton.elim i 0]
    have hnat : (a.1 0).toNat = (b.1 0).toNat := congrArg Fin.val hab
    have ha0 := mem_natOrthant.1 a.2.1 0; have hb0 := mem_natOrthant.1 b.2.1 0; omega
  have hG_zt : HasZTransformOn D' Ω G :=
    hasZTransformOn_congr_on
      (hasZTransformOn_single_support ⟨0, mem_natOrthant.2 fun _ ↦ le_rfl⟩ hΩ_ne hΩ_nz 0 (G 0))
      fun k hk ↦ by by_cases h0 : k = 0 <;> simp [h0, hGk_zero k hk]
  refine ⟨?_, ?_, mem_natOrthant.2 fun _ ↦ le_rfl, Subset.rfl, hΩ_open, htorus, ?_, ?_, hR_hol,
    fun k hk _ _ ↦ by have _ := hfin_conv k hk; exact Summable.of_finite,
    fun k hk _ _ _ _ ↦ by have _ := hfin_conv k hk; exact Summable.of_finite,
    hG0, hGk_zero,
    hasZTransformOn_single_support ⟨0, mem_natOrthant.2 fun _ ↦ le_rfl⟩ hΩ_ne hΩ_nz _ 1,
    hG_zt, ?_, ?_⟩
  · intro j hj
    rcases (by simpa [D] using hj : j = 0 ∨ j = fun _ ↦ (1 : ℤ)) with rfl | rfl <;>
      exact mem_natOrthant.2 fun _ ↦ by norm_num
  · intro j _; dsimp only [A]; split_ifs
    · exact isClosed_graph_toPMap_top ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    · exact isClosed_graph_toPMap_top (ContinuousLinearMap.id ℂ ℂ)
  · intro k hk ⟨j, hj, hnot⟩
    rcases (by simpa [D] using hj : j = 0 ∨ j = fun _ ↦ (1 : ℤ)) with rfl | rfl
    · exact (hnot ⟨k, hk, zero_add k⟩).elim
    · have hk0 : k 0 = 0 := by
        have hnn := mem_natOrthant.1 hk 0; by_contra hne
        exact hnot ⟨k - fun _ ↦ 1, mem_natOrthant.2 fun i ↦ by
          rw [Subsingleton.elim i 0]; simp; omega, funext fun i ↦ by
          rw [Subsingleton.elim i 0]; simp⟩
      have hkne1 : k ≠ fun _ ↦ (1 : ℤ) := fun h ↦ by have h1 := congr_fun h 0; omega
      simp [f, hkne1]
  · intro z hz
    exact isCResolvent_complex_mul (P := pencilOp D A z) (h2add_ne (z 0) (by linarith [hz.2]))
      (fun _ ↦ mem_pencilOp_domain_iff.2 fun j _ ↦ by
        dsimp only [A]; split_ifs <;> exact Submodule.mem_top)
      (fun x hx ↦ by
        rw [pencilOp_apply_eq_sum, Finset.sum_pair hne01]
        simp [A, hne01.symm, applyLinearPMap_toPMap_top, mvZPow_def]; ring)
  · intro j _; by_cases hj : j = 0
    · exact ⟨fun k ↦ (2 : ℂ) • G k,
        fun k _ x ↦ ⟨by simp [A, hj], by simp [A, hj, applyLinearPMap_toPMap_top]⟩,
        hasZTransformOn_congr_on (hasZTransformOn_linear (2 : ℂ) (0 : ℂ) hG_zt hG_zt)
          fun _ _ ↦ by simp⟩
    · exact ⟨G, fun k _ x ↦ ⟨by simp [A, hj], by simp [A, hj, applyLinearPMap_toPMap_top]⟩, hG_zt⟩
  · intro hsol
    have hu_eq : ∀ k ∈ natOrthant 1,
        opDiscreteConv D' (natOrthant 1) G f k = (2 : ℂ)⁻¹ * f k := fun k hk ↦ by
      rw [opDiscreteConv_apply, tsum_eq_single ⟨k, hk, by simp [D']⟩]
      · simp [hG0]
      · intro l hlk
        rw [hGk_zero (k - l.1) l.2.2 (fun h0 ↦ hlk (Subtype.ext (sub_eq_zero.1 h0).symm))]; rfl
    obtain ⟨hdom, heq⟩ := ((isDiffEqInitSol_def D A C f _).1 hsol).1 0
      (mem_natOrthant.2 fun _ ↦ le_rfl)
    rw [sum_attach_applyLinearPMap D A (fun j ↦ opDiscreteConv D' (natOrthant 1) G f (0 + j)) hdom,
      Finset.sum_pair hne01, zero_add, zero_add, hu_eq 0 (mem_natOrthant.2 fun _ ↦ le_rfl),
      hu_eq (fun _ ↦ 1) (mem_natOrthant.2 fun _ ↦ zero_le_one)] at heq
    simp [A, C, f, hne01, hne01.symm, applyLinearPMap_toPMap_top] at heq

/-- Counterexample refuting the vector-space claim for `uniqDiffEq`: `u₁` (converging on
`|z| > 2`) and `u₂` (converging on `0 < |z| < 1`) both belong to `uniqDiffEq D A`, yet `u₁ + u₂`
has no nonempty open convergence domain. -/
theorem uniqDiffEq_not_add_closed_counterexample :
    let D : Finset (Fin 1 → ℤ) := {0}
    let A : (Fin 1 → ℤ) → (ℂ →ₗ.[ℂ] ℂ) := fun _ ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let u₁ : (Fin 1 → ℤ) → ℂ := fun k ↦ if 0 ≤ k 0 then (2 : ℂ) ^ (k 0).toNat else 0
    let u₂ : (Fin 1 → ℤ) → ℂ := fun k ↦ if k 0 < 0 then (1 : ℂ) else 0
    u₁ ∈ uniqDiffEq D A ∧ u₂ ∈ uniqDiffEq D A ∧ u₁ + u₂ ∉ uniqDiffEq D A := by
  intro D A u₁ u₂
  have hzt₁ : HasZTransformOn Set.univ {z : Fin 1 → ℂ | 2 < ‖z 0‖} u₁ := by
    simpa [u₁] using hasZTransformOn_fin1_geom_pos (D := Set.univ) (a := 2) (m₀ := 0) (c := 2)
      two_pos (by simp) ⟨0, trivial⟩ (fun _ ↦ trivial)
  have hzt₂ : HasZTransformOn Set.univ {z : Fin 1 → ℂ | 0 < ‖z 0‖ ∧ ‖z 0‖ < 1} u₂ :=
    hasZTransformOn_congr_on (hasZTransformOn_fin1_geom_neg (m₀ := 1) (1 : ℂ)) fun k _ ↦ by
      simp [u₂, show k 0 ≤ -1 ↔ k 0 < 0 by omega]
  have hA_mem : ∀ {Ω : Set (Fin 1 → ℂ)} {u : (Fin 1 → ℤ) → ℂ}, HasZTransformOn Set.univ Ω u →
      ∀ j ∈ D, (∀ k, u k ∈ (A j).domain) ∧
        HasZTransformOn Set.univ Ω (fun k ↦ applyLinearPMap (A j) (u k)) := fun hu _ _ ↦
    ⟨fun _ ↦ Submodule.mem_top, hasZTransformOn_congr_on hu fun k _ ↦ by
      simp [A, applyLinearPMap_toPMap_top]⟩
  refine ⟨mem_uniqDiffEq_iff.2 ⟨_, isOpen_fin1_gt 2, ⟨fun _ ↦ 3, by simp; norm_num⟩,
      hzt₁, hA_mem hzt₁⟩,
    mem_uniqDiffEq_iff.2 ⟨_, isOpen_fin1_annulus 0 1, ⟨fun _ ↦ (1 / 2 : ℂ), by simp; norm_num⟩,
      hzt₂, hA_mem hzt₂⟩, fun hmem ↦ ?_⟩
  obtain ⟨Ω, _, ⟨z, hz⟩, hzt, _⟩ := mem_uniqDiffEq_iff.1 hmem
  have hza := ((hasZTransformOn_def Set.univ Ω _).1 hzt).2.2 z hz
  have hzn_pos : 0 < ‖z 0‖ := norm_pos_iff.2 (forall_ne_zero_of_hasZTransformAt_one trivial hza 0)
  have hns := ((hasZTransformAt_def Set.univ _ z).1 hza).2 (normSeminorm ℂ ℂ) continuous_norm
  have hcontra : ∀ (e : ℕ → (Set.univ : Set (Fin 1 → ℤ))), Function.Injective e →
      (∀ m, (1 : ℝ) ≤ (normSeminorm ℂ ℂ) ((u₁ + u₂) (e m).1) * mvNormZPow z (-(e m).1)) →
      False := fun e he h1 ↦ by
    have hlim := (Summable.of_nonneg_of_le (fun _ ↦ zero_le_one) h1
      (hns.comp_injective he)).tendsto_atTop_zero
    simp at hlim
  by_cases hle2 : ‖z 0‖ ≤ 2
  · exact hcontra (fun m ↦ ⟨fun _ ↦ (m : ℤ), trivial⟩)
      (fun _ _ h ↦ Int.ofNat.inj (congr_fun (congrArg Subtype.val h) 0)) fun m ↦ by
        have hge0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
        have hnotlt : ¬ ((m : ℤ) < 0) := not_lt.2 hge0
        rw [coe_normSeminorm]
        simp only [Pi.add_apply, u₁, u₂, hge0, hnotlt, ↓reduceIte, add_zero, Int.toNat_natCast,
          norm_pow, Complex.norm_ofNat, mvNormZPow_def, Fin.prod_univ_one, Pi.neg_apply, zpow_neg,
          zpow_natCast, ← div_eq_mul_inv, ← div_pow]
        exact one_le_pow₀ ((one_le_div hzn_pos).2 hle2)
  · exact hcontra (fun m ↦ ⟨fun _ ↦ -((m + 1 : ℕ) : ℤ), trivial⟩)
      (fun a b h ↦ by have h0 := congr_fun (congrArg Subtype.val h) 0; dsimp at h0; omega)
      fun m ↦ by
        have hlt0 : -((m + 1 : ℕ) : ℤ) < 0 := by omega
        have hnotge : ¬ (0 ≤ -((m + 1 : ℕ) : ℤ)) := not_le.2 hlt0
        rw [coe_normSeminorm]
        simp only [Pi.add_apply, u₁, u₂, hlt0, hnotge, ↓reduceIte, zero_add, norm_one, one_mul,
          mvNormZPow_def, Fin.prod_univ_one, Pi.neg_apply, neg_neg, zpow_natCast]
        exact one_le_pow₀ (by linarith)

/-- Counterexample refuting the existence claim in the literal uniqueness theorem: on `X = ℂ`,
`n = 1`, `D = {0}`, `A 0 = I`, `C = I`, `f = u₁ + u₂`, the operator pencil is injective everywhere,
yet the difference equation has no solution in `uniqDiffEq D A`. -/
theorem iniq_existence_counterexample :
    let D : Finset (Fin 1 → ℤ) := {0}
    let A : (Fin 1 → ℤ) → (ℂ →ₗ.[ℂ] ℂ) := fun _ ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let C : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
    let u₁ : (Fin 1 → ℤ) → ℂ := fun k ↦ if 0 ≤ k 0 then (2 : ℂ) ^ (k 0).toNat else 0
    let u₂ : (Fin 1 → ℤ) → ℂ := fun k ↦ if k 0 < 0 then (1 : ℂ) else 0
    (∀ z ∈ (Set.univ : Set (Fin 1 → ℂ)), (pencilOp D A z).ker = ⊥) ∧
      ¬ ∃ u ∈ uniqDiffEq D A, IsDiffEqSol D A C (u₁ + u₂) u := by
  intro D A C u₁ u₂
  refine ⟨fun z _ ↦ (linearPMap_ker_eq_bot_iff _).2 fun x hx h0 ↦ by
      rw [pencilOp_apply_eq_sum] at h0; simpa [D, A, applyLinearPMap_toPMap_top] using h0, ?_⟩
  rintro ⟨u, hu, hsol⟩
  have hueq : u = u₁ + u₂ := funext fun k ↦ by
    obtain ⟨hdom, heq⟩ := (isDiffEqSol_def D A C (u₁ + u₂) u).1 hsol k
    rw [sum_attach_applyLinearPMap D A (fun j ↦ u (k + j)) hdom] at heq
    simpa [D, A, C, applyLinearPMap_toPMap_top] using heq
  exact uniqDiffEq_not_add_closed_counterexample.2.2 (hueq ▸ hu)

/-- Counterexample refuting uniqueness across varying convergence domains in the literal uniqueness
theorem: on `X = ℂ`, `n = 1`, `D = {0, 1}`, `A 0 = -I`, `A 1 = I`, `C = I`, `f = δ₀`, the pencil
`z - 1` is injective on `Ω = {z | z 0 ≠ 1}`, yet two distinct solutions `u₁ = 1_{k ≥ 1}` and
`u₂ = -1_{k ≤ 0}` both belong to `uniqDiffEq D A`. -/
theorem iniq_uniqueness_counterexample :
    let D : Finset (Fin 1 → ℤ) := {0, fun _ ↦ (1 : ℤ)}
    let A : (Fin 1 → ℤ) → (ℂ →ₗ.[ℂ] ℂ) := fun j ↦
      if j = 0 then (-(LinearMap.id : ℂ →ₗ[ℂ] ℂ)).toPMap ⊤
      else (LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    let C : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
    let f : (Fin 1 → ℤ) → ℂ := fun k ↦ if k = 0 then (1 : ℂ) else 0
    let Ω : Set (Fin 1 → ℂ) := {z : Fin 1 → ℂ | z 0 ≠ 1}
    let u₁ : (Fin 1 → ℤ) → ℂ := fun k ↦ if 1 ≤ k 0 then (1 : ℂ) else 0
    let u₂ : (Fin 1 → ℤ) → ℂ := fun k ↦ if k 0 ≤ 0 then (-1 : ℂ) else 0
    IsOpen Ω ∧ Ω.Nonempty ∧ (∀ z ∈ Ω, (pencilOp D A z).ker = ⊥) ∧
      u₁ ∈ uniqDiffEq D A ∧ u₂ ∈ uniqDiffEq D A ∧
      IsDiffEqSol D A C f u₁ ∧ IsDiffEqSol D A C f u₂ ∧ u₁ ≠ u₂ := by
  intro D A C f Ω u₁ u₂
  have hne01 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ (1 : ℤ) := fun h ↦ by
    have h0 := congr_fun h 0; norm_num at h0
  have hzt₁ : HasZTransformOn Set.univ {z : Fin 1 → ℂ | 1 < ‖z 0‖} u₁ := by
    simpa [u₁] using hasZTransformOn_fin1_geom_pos (D := Set.univ) (a := 1) (m₀ := 1) (c := 1)
      one_pos (by simp) ⟨0, trivial⟩ (fun _ ↦ trivial)
  have hzt₂ : HasZTransformOn Set.univ {z : Fin 1 → ℂ | 0 < ‖z 0‖ ∧ ‖z 0‖ < 1} u₂ := by
    simpa [u₂] using hasZTransformOn_fin1_geom_neg (m₀ := 0) (-1 : ℂ)
  have hA_zt : ∀ {Ω' : Set (Fin 1 → ℂ)} {u : (Fin 1 → ℤ) → ℂ}, HasZTransformOn Set.univ Ω' u →
      ∀ j ∈ D, (∀ k, u k ∈ (A j).domain) ∧
        HasZTransformOn Set.univ Ω' (fun k ↦ applyLinearPMap (A j) (u k)) := fun hu j _ ↦ by
    by_cases hj : j = 0
    · exact ⟨fun _ ↦ by simp [A, hj],
        hasZTransformOn_congr_on (hasZTransformOn_linear (-1 : ℂ) (0 : ℂ) hu hu) fun k _ ↦ by
          simp [A, hj, applyLinearPMap_toPMap_top]⟩
    · exact ⟨fun _ ↦ by simp [A, hj],
        hasZTransformOn_congr_on hu fun k _ ↦ by simp [A, hj, applyLinearPMap_toPMap_top]⟩
  have hsol_of : ∀ (u : (Fin 1 → ℤ) → ℂ),
      (∀ k : Fin 1 → ℤ, -u k + u (k + fun _ ↦ 1) = f k) → IsDiffEqSol D A C f u := by
    intro u hstep
    rw [isDiffEqSol_def]
    intro k
    have hdom : ∀ j ∈ D, u (k + j) ∈ (A j).domain := fun j _ ↦ by
      dsimp only [A]; split_ifs <;> exact Submodule.mem_top
    refine ⟨hdom, ?_⟩
    rw [sum_attach_applyLinearPMap D A (fun j ↦ u (k + j)) hdom, Finset.sum_pair hne01]
    simpa [A, C, hne01.symm, applyLinearPMap_toPMap_top] using hstep k
  refine ⟨isOpen_ne.preimage (continuous_apply 0), ⟨0, by simp [Ω]⟩, ?_,
    mem_uniqDiffEq_iff.2 ⟨_, isOpen_fin1_gt 1, ⟨fun _ ↦ 2, by simp⟩, hzt₁, hA_zt hzt₁⟩,
    mem_uniqDiffEq_iff.2 ⟨_, isOpen_fin1_annulus 0 1, ⟨fun _ ↦ (1 / 2 : ℂ), by simp; norm_num⟩,
      hzt₂, hA_zt hzt₂⟩,
    hsol_of u₁ fun k ↦ by
      dsimp only [u₁, f, Pi.add_apply]; by_cases hk0 : k = 0
      · simp [hk0]
      · have hk0' : k 0 ≠ 0 := fun h ↦ hk0 (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
        simp only [hk0, ↓reduceIte]; split_ifs <;> first | omega | norm_num,
    hsol_of u₂ fun k ↦ by
      dsimp only [u₂, f, Pi.add_apply]; by_cases hk0 : k = 0
      · simp [hk0]
      · have hk0' : k 0 ≠ 0 := fun h ↦ hk0 (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
        simp only [hk0, ↓reduceIte]; split_ifs <;> first | omega | norm_num,
    fun h ↦ by have h0 := congr_fun h 0; simp [u₁, u₂] at h0⟩
  intro z hz
  refine (linearPMap_ker_eq_bot_iff _).2 fun x hx h0 ↦ ?_
  rw [pencilOp_apply_eq_sum, Finset.sum_pair hne01] at h0
  simp only [A, hne01.symm, ↓reduceIte, applyLinearPMap_toPMap_top, LinearMap.neg_apply,
    LinearMap.id_apply, mvZPow_def, Fin.prod_univ_one, Pi.zero_apply, zpow_zero, zpow_one,
    smul_eq_mul, one_mul] at h0
  exact (mul_eq_zero.1 (show (z 0 - 1) * x = 0 by linear_combination h0)).resolve_left
    (sub_ne_zero.2 hz)

/-- Annulus counterexample showing why exterior holomorphicity / boundedness at infinity is needed
for `D' = natOrthant n`: `R(z) = z₀ I` is holomorphic and bounded on `{1/2 ≤ |z₀| ≤ 2}`, yet
`resolventKernelVec r R k 1 = 0` for all `k ∈ natOrthant 1`, so
`zTransform (natOrthant 1) G z = 0 ≠ R z` on `Ω = {1/2 < |z₀| < 2}`. -/
theorem example_zan_annulus_counterexample :
    let r : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    let Ω : Set (Fin 1 → ℂ) := {z : Fin 1 → ℂ | 1 / 2 < ‖z 0‖ ∧ ‖z 0‖ < 2}
    let Λ : Set (Fin 1 → ℂ) := {z : Fin 1 → ℂ | 1 / 2 ≤ ‖z 0‖ ∧ ‖z 0‖ ≤ 2}
    let R : (Fin 1 → ℂ) → (ℂ →L[ℂ] ℂ) := fun z ↦ (z 0) • ContinuousLinearMap.id ℂ ℂ
    ∃ hR_cont : ∀ x : ℂ, ContinuousOn (fun z ↦ R z x) (torus r),
      let G := resolventKernel r R (fun _ ↦ one_pos) hR_cont
      (∀ x : ℂ, IsWeaklyHolomorphicOnMV (fun z ↦ R z x) Ω) ∧
      (∀ z ∈ Λ, ∀ x : ℂ, ‖R z x‖ ≤ 2 * ‖x‖) ∧
      (∀ k ∈ natOrthant 1, resolventKernelVec r R k 1 = 0) ∧
      ∀ z ∈ Ω, zTransform (natOrthant 1) G z ≠ R z := by
  intro r Ω Λ R
  have hΩ_open : IsOpen Ω := isOpen_fin1_annulus (1 / 2) 2
  have hR_hol : ∀ x : ℂ, IsWeaklyHolomorphicOnMV (fun z ↦ R z x) Ω := fun x ↦
    (isWeaklyHolomorphicOnMV_def _ _).2 ⟨hΩ_open, fun ℓ ↦ by
      rw [show (fun z : Fin 1 → ℂ ↦ ℓ (R z x)) = fun z ↦ z 0 * ℓ x from
        funext fun z ↦ by simp [R, strongDual_complex_mul]]
      exact (differentiable_apply 0).differentiableOn.mul (differentiableOn_const _)⟩
  have htorus : torus r ⊆ Ω := fun z hz ↦ by
    have h0 : ‖z 0‖ = 1 := mem_torus.1 hz 0; exact ⟨by linarith, by linarith⟩
  let hR_cont : ∀ x : ℂ, ContinuousOn (fun z ↦ R z x) (torus r) := fun x ↦
    (continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono htorus
  have hkern0 : ∀ k ∈ natOrthant 1, resolventKernelVec r R k 1 = 0 := fun k hk ↦ by
    have hk0 : 0 ≤ k 0 := mem_natOrthant.1 hk 0
    have hsp_nz : ∀ w ∈ Metric.sphere (0 : ℂ) 1, w ≠ 0 := fun w hw ↦ by
      have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      exact norm_pos_iff.1 (by linarith)
    have hcongr : Set.EqOn (fun w : ℂ ↦ w ^ (k 0 - 1) * R (fun _ ↦ w) 1)
        (fun w ↦ (w - 0) ^ (k 0)) (Metric.sphere 0 1) := fun w hw ↦ by
      simp only [R, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, sub_zero]
      nth_rw 2 [← zpow_one w]
      rw [← zpow_add₀ (hsp_nz w hw), show k 0 - 1 + 1 = k 0 by omega]
    have hcont_sp : ContinuousOn (fun w : ℂ ↦ w ^ (k 0 - 1) * R (fun _ ↦ w) 1)
        (Metric.sphere 0 1) :=
      ((continuousOn_id.sub continuousOn_const).zpow₀ (k 0) fun w hw ↦ Or.inl (by
        dsimp only [Pi.sub_apply, id_eq]; rw [sub_zero]; exact hsp_nz w hw)).congr fun w hw ↦
        hcongr hw
    rw [resolventKernelVec_fin1_complex one_pos R k 1 hcont_sp,
      circleIntegral.integral_congr one_pos.le hcongr,
      circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 1, mul_zero]
  refine ⟨hR_cont, hR_hol, fun z hz x ↦ ?_, hkern0, fun z hz heq ↦ ?_⟩
  · simp only [R, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right hz.2 (norm_nonneg x)
  · have hG0 : ∀ k ∈ natOrthant 1, resolventKernel r R (fun _ ↦ one_pos) hR_cont k = 0 :=
      fun k hk ↦ by
        ext
        rw [show resolventKernel r R (fun _ ↦ one_pos) hR_cont k 1 = resolventKernelVec r R k 1
          from resolventKernel_apply r R _ _ _ _, hkern0 k hk]; rfl
    rw [zTransform_congr_on hG0 z,
      show zTransform (natOrthant 1) (fun _ ↦ (0 : ℂ →L[ℂ] ℂ)) z = 0 from
        by simp [zTransform_apply]] at heq
    have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) heq
    simp only [zero_apply, R, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at h1
    have hpos : 0 < ‖z 0‖ := by linarith [hz.1]
    rw [← h1, norm_zero] at hpos; exact lt_irrefl 0 hpos

end LiteralCounterexamples

end Papers.arxiv_2602_13381
