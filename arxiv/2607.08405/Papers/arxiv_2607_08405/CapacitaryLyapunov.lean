module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A capacitary
   approach to Lyapunov-type inequalities for elliptic problems on weighted graphs",
   arXiv:2607.08405, https://arxiv.org/abs/2607.08405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08405.VariationalEigenvalues

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Point $p$-Capacity, Capacitary Radii, and Intrinsic Lyapunov Inequalities

Point $p$-capacity, the capacitary radii $\mathcal{R}_p(\Omega)$ and $\mathcal{R}_{p,s}(\Omega)$,
the Dirichlet problem for the discrete $p$-Laplacian `SimpleGraph.pLaplacian`, and the intrinsic
capacitary Lyapunov-type inequalities on connected locally finite weighted graphs
(`arXiv:2607.08405`), proved under standard Lean axioms.

## Main declarations

- **Point $p$-capacity**: `pointCap`, `pointCap_nonneg`, `pointCap_le_pEnergy`,
  `pointCap_le_div`, `le_pointCap_of_forall`, `pointCap_pos`, `pEnergy_single`, `pointCap_lt_top`,
  `localizedEigenvalue_singleton_eq_pointCap_div`.
- **Capacitary radii $\mathcal{R}_p(\Omega)$ and $\mathcal{R}_{p,s}(\Omega)$**: `capRadius`,
  `capRadius_eq_sup'`, `capRadius_pos`, `inv_capRadius_le_pointCap`, `capRadius_le_of_forall`,
  `capRadius_le_inv_of_forall`, `capRadiusS`, `capRadiusS_bddAbove`, `capRadiusS_attained`,
  `capRadiusS_nonneg`, `capRadiusS_pos`, `inv_capRadiusS_le`, `capRadiusS_le_of_forall`.
- **Dirichlet problem and intrinsic Lyapunov inequalities**: `IsDirichletSol`,
  `lyapunov_capRadius`, `lyapunov_capRadiusS`, `thm_cap_lyap`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`):
- Section 2.5: `pointCap`, `pointCap_pos`, `pointCap_lt_top`,
  `localizedEigenvalue_singleton_eq_pointCap_div`, `capRadius`, `capRadius_pos`, `capRadiusS`,
  `capRadiusS_attained`, `capRadiusS_pos`.
- Section 3: `IsDirichletSol`.
- Section 3.1 and Section 5.1: `lyapunov_capRadius`, `lyapunov_capRadiusS`, `thm_cap_lyap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

/-! ### Private Helpers -/

section Helpers

variable {V : Type*}

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma dirichletSpaceEquiv_symm_smul (Ω : Finset V) (c : ℝ) (v : Ω → ℝ) :
    ((dirichletSpaceEquiv Ω).symm (c • v) : V → ℝ) =
      c • ((dirichletSpaceEquiv Ω).symm v : V → ℝ) := by rw [LinearEquiv.map_smul]; rfl

private lemma rpow_neg_inv_mul_p {a p : ℝ} (ha : 0 < a) (hp : p ≠ 0) :
    (a ^ (-1 / p)) ^ p = a⁻¹ := by
  rw [← Real.rpow_mul ha.le, show (-1 / p) * p = -1 by field_simp [hp], Real.rpow_neg_one]

private lemma exists_mem_ne_zero_of_dirichletSpace {Ω : Finset V} {u : V → ℝ}
    (hu : u ∈ dirichletSpace V Ω) (hu_ne : u ≠ 0) : ∃ x ∈ Ω, u x ≠ 0 := by
  classical
  by_contra h; push Not at h
  exact hu_ne (funext fun x ↦ if hx : x ∈ Ω then h x hx else hu x hx)

private lemma pEnergy_pos_of_ne_zero [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 0 < p)
    {Ω : Finset V} {u : V → ℝ} (hu : u ∈ dirichletSpace V Ω) (hu_ne : u ≠ 0) :
    0 < pEnergy ω p u :=
  lt_of_le_of_ne (pEnergy_nonneg hω.nonneg p u)
    fun h0 ↦ hu_ne ((pEnergy_eq_zero_iff hG hω hp hu).mp h0.symm)

private lemma energyNormalize_mem_sphere {ω : V → V → ℝ} {p : ℝ} (hp : 0 < p) {Ω : Finset V}
    {u : V → ℝ} (hu : u ∈ dirichletSpace V Ω) (hEu : 0 < pEnergy ω p u) :
    ((dirichletSpaceEquiv Ω).symm
        ((pEnergy ω p u) ^ (-1 / p) • dirichletSpaceEquiv Ω ⟨u, hu⟩) : V → ℝ) =
      (pEnergy ω p u) ^ (-1 / p) • u ∧
    pEnergy ω p ((dirichletSpaceEquiv Ω).symm
        ((pEnergy ω p u) ^ (-1 / p) • dirichletSpaceEquiv Ω ⟨u, hu⟩) : V → ℝ) = 1 := by
  have hcoe : ((dirichletSpaceEquiv Ω).symm
      ((pEnergy ω p u) ^ (-1 / p) • dirichletSpaceEquiv Ω ⟨u, hu⟩) : V → ℝ) =
      (pEnergy ω p u) ^ (-1 / p) • u := by rw [dirichletSpaceEquiv_symm_smul]; simp
  refine ⟨hcoe, ?_⟩
  rw [hcoe, pEnergy_smul ω hp.ne', abs_of_pos (Real.rpow_pos_of_pos hEu _),
    rpow_neg_inv_mul_p hEu hp.ne', inv_mul_cancel₀ hEu.ne']

private lemma abs_rpow_sub_two_mul_self_mul {p : ℝ} (hp : 1 < p) (t : ℝ) :
    (|t| ^ (p - 2) * t) * t = |t| ^ p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hpos : 0 < |t| := abs_pos.mpr ht
    rw [mul_assoc, show t * t = |t| ^ (2 : ℝ) by rw [Real.rpow_two, sq_abs, sq],
      ← Real.rpow_add hpos, show p - 2 + 2 = p by ring]

end Helpers

/-! ### Point $p$-Capacity and Capacitary Radii -/

section PointCapacityAndRadii

variable {V : Type*}

/-- The point $p$-capacity of a vertex `x` relative to a finite domain `Ω`:
`Cap_p(x, Ω) = inf {E_p(φ) | φ ∈ X_V(Ω), φ(x) = 1}`. -/
noncomputable def pointCap (ω : V → V → ℝ) (p : ℝ) (Ω : Finset V) (x : V) : ℝ :=
  sInf {E : ℝ | ∃ φ ∈ dirichletSpace V Ω, φ x = 1 ∧ E = pEnergy ω p φ}

lemma pointCap_def (ω : V → V → ℝ) (p : ℝ) (Ω : Finset V) (x : V) :
    pointCap ω p Ω x =
      sInf {E : ℝ | ∃ φ ∈ dirichletSpace V Ω, φ x = 1 ∧ E = pEnergy ω p φ} := by rfl

/-- `pointCap` is nonnegative whenever the edge weights `ω` are nonnegative. -/
theorem pointCap_nonneg {ω : V → V → ℝ} (hω : ∀ x y, 0 ≤ ω x y) (p : ℝ) (Ω : Finset V)
    (x : V) : 0 ≤ pointCap ω p Ω x := by
  rw [pointCap_def]
  exact Real.sInf_nonneg fun E ⟨φ, _, _, hE⟩ ↦ hE ▸ pEnergy_nonneg hω p φ

/-- Any test function `φ ∈ dirichletSpace V Ω` with `φ x = 1` bounds `pointCap` from above. -/
theorem pointCap_le_pEnergy {ω : V → V → ℝ} (hω : ∀ x y, 0 ≤ ω x y) (p : ℝ)
    {Ω : Finset V} {x : V} {φ : V → ℝ} (hφ : φ ∈ dirichletSpace V Ω) (hφx : φ x = 1) :
    pointCap ω p Ω x ≤ pEnergy ω p φ := by
  rw [pointCap_def]
  exact csInf_le ⟨0, fun E ⟨ψ, _, _, hE⟩ ↦ hE ▸ pEnergy_nonneg hω p ψ⟩ ⟨φ, hφ, hφx, rfl⟩

/-- Any test function `φ ∈ dirichletSpace V Ω` with `φ x ≠ 0` bounds `pointCap` by
`E_p(φ) / |φ x|^p`. -/
theorem pointCap_le_div {ω : V → V → ℝ} (hω : ∀ x y, 0 ≤ ω x y) {p : ℝ} (hp : p ≠ 0)
    {Ω : Finset V} {x : V} {φ : V → ℝ} (hφ : φ ∈ dirichletSpace V Ω) (hφx : φ x ≠ 0) :
    pointCap ω p Ω x ≤ pEnergy ω p φ / |φ x| ^ p := by
  let ψ : V → ℝ := (φ x)⁻¹ • φ
  have hψx : ψ x = 1 := by dsimp only [ψ]; rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφx]
  have hle := pointCap_le_pEnergy hω p ((dirichletSpace V Ω).smul_mem (φ x)⁻¹ hφ) hψx
  rwa [pEnergy_smul ω hp, abs_inv, Real.inv_rpow (abs_nonneg _), inv_mul_eq_div] at hle

/-- Lower bound criterion for `pointCap` when `x ∈ Ω`. -/
theorem le_pointCap_of_forall {ω : V → V → ℝ} {p c : ℝ} {Ω : Finset V} {x : V}
    (hx : x ∈ Ω) (hc : ∀ φ ∈ dirichletSpace V Ω, φ x = 1 → c ≤ pEnergy ω p φ) :
    c ≤ pointCap ω p Ω x := by
  classical
  let φ₀ : V → ℝ := Pi.single x 1
  rw [pointCap_def]
  exact le_csInf ⟨pEnergy ω p φ₀, φ₀, single_mem_dirichletSpace hx 1, Pi.single_eq_same x 1, rfl⟩
    fun E ⟨φ, hφ, hφx, hE⟩ ↦ hE ▸ hc φ hφ hφx

/-- On an infinite connected locally finite graph with compatible edge weights, `pointCap ω p Ω x`
is strictly positive for every `x ∈ Ω` and `p > 1`. -/
theorem pointCap_pos [Infinite V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 1 < p) {Ω : Finset V}
    (hΩ : Ω.Nonempty) {x : V} (hx : x ∈ Ω) : 0 < pointCap ω p Ω x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨C, hC_pos, hC⟩ := exists_linftyNorm_le_mul_pEnergy hG hω hp.le hΩ
  refine lt_of_lt_of_le (Real.rpow_pos_of_pos (inv_pos.mpr hC_pos) p)
    (le_pointCap_of_forall hx fun φ hφ hφx ↦ ?_)
  have h1 : 1 ≤ C * (pEnergy ω p φ) ^ (1 / p) :=
    (by rw [hφx, abs_one] : (1 : ℝ) = |φ x|).trans_le ((abs_le_linftyNorm hx).trans (hC φ hφ))
  have hr := Real.rpow_le_rpow (inv_pos.mpr hC_pos).le
    ((inv_le_iff_one_le_mul₀ hC_pos).mpr (by linarith)) hp0.le
  rwa [← Real.rpow_mul (pEnergy_nonneg hω.nonneg p φ), one_div_mul_cancel hp0.ne',
    Real.rpow_one] at hr

/-- Exact $p$-energy of the indicator function `Pi.single x 1` on a locally finite weighted graph
for `p > 0`. -/
theorem pEnergy_single [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 0 < p) (x : V) :
    pEnergy ω p (Pi.single x (1 : ℝ)) = ∑ y ∈ G.neighborFinset x, ω x y := by
  let δ : V → ℝ := Pi.single x 1
  change pEnergy ω p δ = ∑ y ∈ G.neighborFinset x, ω x y
  rw [pEnergy_eq_sum_finset hω hp (single_mem_dirichletSpace (Finset.mem_singleton_self x) 1)]
  let T : Finset V := {x} ∪ ({x} : Finset V).biUnion (fun v ↦ G.neighborFinset v)
  have hT_eq : T = insert x (G.neighborFinset x) := by ext z; simp [T]
  have hx_not_mem : x ∉ G.neighborFinset x := G.notMem_neighborFinset_self x
  have hsum_x : (∑ y ∈ G.neighborFinset x, ω x y * |δ y - δ x| ^ p) =
      ∑ y ∈ G.neighborFinset x, ω x y := Finset.sum_congr rfl fun y hy ↦ by
    have hyx : y ≠ x := fun h ↦ hx_not_mem (h ▸ hy)
    simp [δ, Pi.single_eq_of_ne hyx, Pi.single_eq_same]
  have hsum_nb : ∀ z ∈ G.neighborFinset x,
      (∑ y ∈ G.neighborFinset z, ω z y * |δ y - δ z| ^ p) = ω x z := fun z hz ↦ by
    have hzx : z ≠ x := fun h ↦ hx_not_mem (h ▸ hz)
    have hxz : x ∈ G.neighborFinset z :=
      (G.mem_neighborFinset z x).mpr ((G.mem_neighborFinset x z).mp hz).symm
    rw [Finset.sum_eq_single x (fun y _ hyx ↦
      by simp [δ, Pi.single_eq_of_ne hyx, Pi.single_eq_of_ne hzx, Real.zero_rpow hp.ne'])
      (fun hx ↦ absurd hxz hx)]
    simp [δ, Pi.single_eq_same, Pi.single_eq_of_ne hzx, Real.one_rpow, hω.symm z x]
  change (1 / 2 : ℝ) * ∑ z ∈ T, ∑ y ∈ G.neighborFinset z, ω z y * |δ y - δ z| ^ p =
    ∑ y ∈ G.neighborFinset x, ω x y
  rw [hT_eq, Finset.sum_insert hx_not_mem, hsum_x, Finset.sum_congr rfl hsum_nb]; ring

/-- Evaluating `pointCap` at `Pi.single x 1` shows that `pointCap ω p Ω x` is bounded above by the
weighted degree `∑ y ∈ G.neighborFinset x, ω x y` whenever `x ∈ Ω` and `0 < p`. -/
theorem pointCap_lt_top {G : SimpleGraph V} [G.LocallyFinite] {ω : V → V → ℝ}
    (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 0 < p) {Ω : Finset V} {x : V} (hx : x ∈ Ω) :
    pointCap ω p Ω x ≤ ∑ y ∈ G.neighborFinset x, ω x y := by
  classical
  let δ : V → ℝ := Pi.single x 1
  have hle :=
    pointCap_le_pEnergy hω.nonneg p (single_mem_dirichletSpace hx 1) (by simp [δ] : δ x = 1)
  rwa [pEnergy_single hω hp x] at hle

/-- For a singleton `A = {x}` with `x ∈ Ω`,
`localizedEigenvalue ω μ p Ω {x} = pointCap ω p Ω x / μ x`. -/
theorem localizedEigenvalue_singleton_eq_pointCap_div {ω : V → V → ℝ}
    (hω : ∀ y z, 0 ≤ ω y z) {μ : V → ℝ} {p : ℝ} (hp : 0 < p) {Ω : Finset V} {x : V}
    (hx : x ∈ Ω) (hμx : 0 < μ x) :
    localizedEigenvalue ω μ p Ω {x} = pointCap ω p Ω x / μ x := by
  have hμ_sing : ∀ y ∈ ({x} : Finset V), 0 ≤ μ y := fun y hy ↦ by
    rw [Finset.mem_singleton.mp hy]; exact hμx.le
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hμx]
    refine le_pointCap_of_forall hx fun φ hφ hφx ↦ ?_
    have hnorm_pos : 0 < lpNorm μ {x} p φ := by
      rw [lpNorm_def, Finset.sum_singleton, hφx, abs_one, Real.one_rpow, mul_one]
      exact Real.rpow_pos_of_pos hμx _
    have hrpow : (lpNorm μ {x} p φ) ^ p = μ x := by
      rw [lpNorm_rpow hp hμ_sing φ, Finset.sum_singleton, hφx, abs_one, Real.one_rpow, mul_one]
    have hle := localizedEigenvalue_le_div hω hφ hnorm_pos
    rw [hrpow] at hle; exact (le_div_iff₀ hμx).mp hle
  · rw [localizedEigenvalue_def]
    have hnonempty : {r : ℝ | ∃ u ∈ dirichletSpace V Ω,
        0 < lpNorm μ {x} p u ∧ r = pEnergy ω p u / (lpNorm μ {x} p u) ^ p}.Nonempty := by
      classical
      let δ : V → ℝ := Pi.single x 1
      have hnorm_pos : 0 < lpNorm μ {x} p δ := by
        rw [lpNorm_def, Finset.sum_singleton]; dsimp only [δ]
        rw [Pi.single_eq_same, abs_one, Real.one_rpow, mul_one]; exact Real.rpow_pos_of_pos hμx _
      exact ⟨_, δ, single_mem_dirichletSpace hx 1, hnorm_pos, rfl⟩
    refine le_csInf hnonempty fun r ⟨u, hu, hden, hr⟩ ↦ ?_
    have hrpow : (lpNorm μ {x} p u) ^ p = μ x * |u x| ^ p := by
      rw [lpNorm_rpow hp hμ_sing u, Finset.sum_singleton]
    have hux_ne : u x ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero, Real.zero_rpow hp.ne', mul_zero] at hrpow
      exact (Real.rpow_pos_of_pos hden p).ne' hrpow
    rw [hr, hrpow, ← div_div, div_right_comm]
    exact div_le_div_of_nonneg_right (pointCap_le_div hω hp.ne' hu hux_ne) hμx.le

/-- The capacitary radius `ℛ_p(Ω) = max_{x ∈ Ω} Cap_p(x, Ω)⁻¹`. -/
noncomputable def capRadius (ω : V → V → ℝ) (p : ℝ) (Ω : Finset V) : ℝ :=
  sSup ((fun x ↦ (pointCap ω p Ω x)⁻¹) '' (Ω : Set V))

lemma capRadius_def (ω : V → V → ℝ) (p : ℝ) (Ω : Finset V) :
    capRadius ω p Ω = sSup ((fun x ↦ (pointCap ω p Ω x)⁻¹) '' (Ω : Set V)) := by rfl

/-- For nonempty `Ω`, `capRadius ω p Ω` equals `Ω.sup' hΩ (fun x ↦ (pointCap ω p Ω x)⁻¹)`. -/
theorem capRadius_eq_sup' {Ω : Finset V} (hΩ : Ω.Nonempty) (ω : V → V → ℝ) (p : ℝ) :
    capRadius ω p Ω = Ω.sup' hΩ (fun x ↦ (pointCap ω p Ω x)⁻¹) := by
  rw [capRadius_def]; exact le_antisymm
    (csSup_le (Set.Nonempty.image _ hΩ) fun _ ⟨x, hx, h⟩ ↦
      h ▸ Finset.le_sup' (fun y ↦ (pointCap ω p Ω y)⁻¹) hx)
    (Finset.sup'_le hΩ _ fun x hx ↦ le_csSup (Ω.finite_toSet.image _).bddAbove ⟨x, hx, rfl⟩)

/-- `capRadius ω p Ω` is strictly positive for any nonempty finite set `Ω` and `p > 1`. -/
theorem capRadius_pos [Infinite V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 1 < p) {Ω : Finset V}
    (hΩ : Ω.Nonempty) : 0 < capRadius ω p Ω := by
  have ⟨x, hx⟩ := hΩ; rw [capRadius_def]
  exact lt_of_lt_of_le (inv_pos.mpr (pointCap_pos hG hω hp hΩ hx))
    (le_csSup (Ω.finite_toSet.image _).bddAbove ⟨x, hx, rfl⟩)

/-- For every `x ∈ Ω`, `(capRadius ω p Ω)⁻¹ ≤ pointCap ω p Ω x`. -/
theorem inv_capRadius_le_pointCap [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {p : ℝ} (hp : 1 < p)
    {Ω : Finset V} {x : V} (hx : x ∈ Ω) : (capRadius ω p Ω)⁻¹ ≤ pointCap ω p Ω x := by
  rw [capRadius_def]; exact inv_le_of_inv_le₀ (pointCap_pos hG hω hp ⟨x, hx⟩ hx)
    (le_csSup (Ω.finite_toSet.image _).bddAbove ⟨x, hx, rfl⟩)

/-- Upper bound criterion for `capRadius` from pointwise upper bounds on `(pointCap ω p Ω x)⁻¹`. -/
theorem capRadius_le_of_forall {Ω : Finset V} (hΩ : Ω.Nonempty) (ω : V → V → ℝ) (p : ℝ)
    {C : ℝ} (hC : ∀ x ∈ Ω, (pointCap ω p Ω x)⁻¹ ≤ C) : capRadius ω p Ω ≤ C := by
  rw [capRadius_def]; exact csSup_le (Set.Nonempty.image _ hΩ) fun _ ⟨x, hx, h⟩ ↦ h ▸ hC x hx

/-- Upper bound `capRadius ω p Ω ≤ C⁻¹` from a uniform positive lower bound
`C ≤ pointCap ω p Ω x` for all `x ∈ Ω`. -/
theorem capRadius_le_inv_of_forall {Ω : Finset V} (hΩ : Ω.Nonempty) (ω : V → V → ℝ) (p : ℝ)
    {C : ℝ} (hCpos : 0 < C) (hC : ∀ x ∈ Ω, C ≤ pointCap ω p Ω x) :
    capRadius ω p Ω ≤ C⁻¹ :=
  capRadius_le_of_forall hΩ ω p fun x hx ↦ inv_anti₀ hCpos (hC x hx)

/-- The $\ell^s$-capacitary radius
`ℛ_{p,s}(Ω) = sup {‖u‖_{ℓ^{ps'}(Ω, μ)}^p / E_p(u) | u ∈ X_V(Ω), u ≠ 0}` where `s'` is
`s.conjExponent`. -/
noncomputable def capRadiusS (ω : V → V → ℝ) (μ : V → ℝ) (p s : ℝ) (Ω : Finset V) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ dirichletSpace V Ω, u ≠ 0 ∧
    r = (lpNorm μ Ω (p * s.conjExponent) u) ^ p / pEnergy ω p u}

lemma capRadiusS_def (ω : V → V → ℝ) (μ : V → ℝ) (p s : ℝ) (Ω : Finset V) :
    capRadiusS ω μ p s Ω =
      sSup {r : ℝ | ∃ u ∈ dirichletSpace V Ω, u ≠ 0 ∧
        r = (lpNorm μ Ω (p * s.conjExponent) u) ^ p / pEnergy ω p u} := by rfl

private lemma lpNorm_rpow_p_eq_sum {μ : V → ℝ} {Ω : Finset V} (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    {p s : ℝ} (hp : 0 < p) (hs : 1 < s) (u : V → ℝ) :
    (lpNorm μ Ω (p * s.conjExponent) u) ^ p =
      (∑ x ∈ Ω, μ x * |u x| ^ (p * s.conjExponent)) ^ (1 / s.conjExponent) := by
  have hs' : 1 < s.conjExponent := (Real.HolderConjugate.conjExponent hs).symm.lt
  have hsum_nn : 0 ≤ ∑ x ∈ Ω, μ x * |u x| ^ (p * s.conjExponent) :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg (hμ x hx) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [lpNorm_def, ← Real.rpow_mul hsum_nn]
  congr 1; field_simp [hp.ne', (zero_lt_one.trans hs').ne']

private lemma capRadiusS_exists_max [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} {Ω : Finset V}
    (hμ : ∀ x ∈ Ω, 0 ≤ μ x) {p s : ℝ} (hp : 1 < p) (hs : 1 < s) (hΩ : Ω.Nonempty) :
    ∃ (M : ℝ) (u_star : V → ℝ),
      u_star ∈ dirichletSpace V Ω ∧ u_star ≠ 0 ∧
      M = (lpNorm μ Ω (p * s.conjExponent) u_star) ^ p / pEnergy ω p u_star ∧
      (∀ u ∈ dirichletSpace V Ω, u ≠ 0 →
        (lpNorm μ Ω (p * s.conjExponent) u) ^ p / pEnergy ω p u ≤ M) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs' : 1 < s.conjExponent := (Real.HolderConjugate.conjExponent hs).symm.lt
  have hps' : 0 < p * s.conjExponent := mul_pos hp0 (zero_lt_one.trans hs')
  let F : (Ω → ℝ) → ℝ := fun v ↦
    (lpNorm μ Ω (p * s.conjExponent) ((dirichletSpaceEquiv Ω).symm v : V → ℝ)) ^ p
  have hF_eq : F = fun v ↦
      (∑ x : Ω, μ x.1 * |v x| ^ (p * s.conjExponent)) ^ (1 / s.conjExponent) :=
    funext fun v ↦ by
      dsimp only [F]
      rw [lpNorm_rpow_p_eq_sum hμ hp0 hs, ← Finset.sum_coe_sort Ω
        (fun x ↦ μ x * |((dirichletSpaceEquiv Ω).symm v : V → ℝ) x| ^ (p * s.conjExponent))]
      exact congrArg (· ^ (1 / s.conjExponent))
        (Finset.sum_congr rfl fun x _ ↦ by rw [dirichletSpaceEquiv_symm_apply_coe])
  have hF_cont : Continuous F := hF_eq ▸ Continuous.rpow_const (continuous_finset_sum_real
    Finset.univ fun x _ ↦ continuous_const.mul ((continuous_apply x).abs.rpow_const
      fun _ ↦ Or.inr hps'.le)) fun _ ↦ Or.inr (one_div_nonneg.mpr (zero_lt_one.trans hs').le)
  let v₀ : Ω → ℝ := fun _ ↦ 1
  let u₀ : V → ℝ := ((dirichletSpaceEquiv Ω).symm v₀ : V → ℝ)
  have hu₀_ne : u₀ ≠ 0 := by
    have ⟨x, hx⟩ := hΩ; intro h0
    have h1 := congrFun h0 x; dsimp only [u₀, v₀] at h1
    rw [Pi.zero_apply, dirichletSpaceEquiv_symm_apply_of_mem Ω _ hx] at h1; exact one_ne_zero h1
  have hE₀_pos : 0 < pEnergy ω p u₀ :=
    pEnergy_pos_of_ne_zero hG hω hp0 ((dirichletSpaceEquiv Ω).symm v₀).2 hu₀_ne
  have hv₀_mem : (pEnergy ω p u₀) ^ (-1 / p) • v₀ ∈
      {v : Ω → ℝ | pEnergy ω p ((dirichletSpaceEquiv Ω).symm v : V → ℝ) = 1} := by
    simpa [u₀] using (energyNormalize_mem_sphere hp0 ((dirichletSpaceEquiv Ω).symm v₀).2 hE₀_pos).2
  obtain ⟨v_star, hv_star_mem, hv_star_max⟩ :=
    (isCompact_energySphere hG hω hp.le hΩ).exists_isMaxOn ⟨_, hv₀_mem⟩ hF_cont.continuousOn
  let u_star : V → ℝ := ((dirichletSpaceEquiv Ω).symm v_star : V → ℝ)
  have hu_star_mem : u_star ∈ dirichletSpace V Ω := ((dirichletSpaceEquiv Ω).symm v_star).2
  have hu_star_ne : u_star ≠ 0 := fun h0 ↦ by
    have hE0 := (pEnergy_eq_zero_iff hG hω hp0 hu_star_mem).mpr h0
    have h1 : pEnergy ω p u_star = 1 := hv_star_mem; linarith
  refine ⟨F v_star, u_star, hu_star_mem, hu_star_ne,
    by simp [F, u_star, show pEnergy ω p u_star = 1 from hv_star_mem], fun u hu hu_ne ↦ ?_⟩
  have hEu_pos : 0 < pEnergy ω p u := pEnergy_pos_of_ne_zero hG hω hp0 hu hu_ne
  obtain ⟨hv_coe, hv_mem⟩ := energyNormalize_mem_sphere hp0 hu hEu_pos
  have hle : F ((pEnergy ω p u) ^ (-1 / p) • dirichletSpaceEquiv Ω ⟨u, hu⟩) ≤ F v_star :=
    hv_star_max hv_mem
  dsimp only [F] at hle
  rwa [hv_coe, lpNorm_smul hps' hμ, abs_of_pos (Real.rpow_pos_of_pos hEu_pos _),
    Real.mul_rpow (Real.rpow_pos_of_pos hEu_pos _).le (lpNorm_nonneg hμ _ _),
    rpow_neg_inv_mul_p hEu_pos hp0.ne', inv_mul_eq_div] at hle

/-- The set defining `capRadiusS` is bounded above. -/
theorem capRadiusS_bddAbove [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} {Ω : Finset V}
    (hμ : ∀ x ∈ Ω, 0 ≤ μ x) {p s : ℝ} (hp : 1 < p) (hs : 1 < s) (hΩ : Ω.Nonempty) :
    BddAbove {r : ℝ | ∃ u ∈ dirichletSpace V Ω, u ≠ 0 ∧
      r = (lpNorm μ Ω (p * s.conjExponent) u) ^ p / pEnergy ω p u} :=
  have ⟨M, _, _, _, _, hM_le⟩ := capRadiusS_exists_max hG hω hμ hp hs hΩ
  ⟨M, by rintro r ⟨u, hu, hu_ne, rfl⟩; exact hM_le u hu hu_ne⟩

/-- The supremum defining `capRadiusS` is attained by a nonzero function in `dirichletSpace V Ω`. -/
theorem capRadiusS_attained [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} {Ω : Finset V}
    (hμ : ∀ x ∈ Ω, 0 ≤ μ x) {p s : ℝ} (hp : 1 < p) (hs : 1 < s) (hΩ : Ω.Nonempty) :
    ∃ u ∈ dirichletSpace V Ω,
      u ≠ 0 ∧
      capRadiusS ω μ p s Ω = (lpNorm μ Ω (p * s.conjExponent) u) ^ p / pEnergy ω p u := by
  obtain ⟨M, u_star, hu_star, hu_star_ne, hM_eq, hM_le⟩ :=
    capRadiusS_exists_max hG hω hμ hp hs hΩ
  have hsup : capRadiusS ω μ p s Ω = M := by
    rw [capRadiusS_def]
    exact le_antisymm (Real.sSup_le (by rintro r ⟨u, hu, hu_ne, rfl⟩; exact hM_le u hu hu_ne)
        (hM_eq ▸ div_nonneg (Real.rpow_nonneg (lpNorm_nonneg hμ _ _) p)
          (pEnergy_nonneg hω.nonneg p u_star)))
      (le_csSup (capRadiusS_bddAbove hG hω hμ hp hs hΩ) ⟨u_star, hu_star, hu_star_ne, hM_eq⟩)
  exact ⟨u_star, hu_star, hu_star_ne, hsup.trans hM_eq⟩

/-- `capRadiusS` is nonnegative whenever edge weights `ω` and vertex weights `μ` on `Ω` are
nonnegative. -/
theorem capRadiusS_nonneg {ω : V → V → ℝ} (hω : ∀ x y, 0 ≤ ω x y) {μ : V → ℝ}
    {Ω : Finset V} (hμ : ∀ x ∈ Ω, 0 ≤ μ x) (p s : ℝ) : 0 ≤ capRadiusS ω μ p s Ω := by
  rw [capRadiusS_def]; exact Real.sSup_nonneg fun r ⟨u, _, _, hr⟩ ↦
    hr ▸ div_nonneg (Real.rpow_nonneg (lpNorm_nonneg hμ _ u) p) (pEnergy_nonneg hω p u)

/-- `capRadiusS ω μ p s Ω` is strictly positive for `p > 1`, `s > 1`, and nonempty `Ω`. -/
theorem capRadiusS_pos [Infinite V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {p s : ℝ} (hp : 1 < p) (hs : 1 < s) {Ω : Finset V} (hΩ : Ω.Nonempty) :
    0 < capRadiusS ω μ p s Ω := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs' : 1 < s.conjExponent := (Real.HolderConjugate.conjExponent hs).symm.lt
  have hps' : 0 < p * s.conjExponent := mul_pos hp0 (zero_lt_one.trans hs')
  obtain ⟨u, hu, hu_ne, hR⟩ := capRadiusS_attained hG hω (fun x _ ↦ (hμ x).le) hp hs hΩ
  rw [hR]
  exact div_pos (Real.rpow_pos_of_pos (lpNorm_pos_of_ne_zero hps' (fun x _ ↦ hμ x)
    (exists_mem_ne_zero_of_dirichletSpace hu hu_ne)) p)
    (pEnergy_pos_of_ne_zero hG hω hp0 hu hu_ne)

/-- Variational lower bound: for any nonzero `u ∈ dirichletSpace V Ω`,
`(capRadiusS ω μ p s Ω)⁻¹ ≤ pEnergy ω p u / (lpNorm μ Ω (p * s.conjExponent) u) ^ p`. -/
theorem inv_capRadiusS_le [Infinite V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {p s : ℝ} (hp : 1 < p) (hs : 1 < s) {Ω : Finset V} {u : V → ℝ}
    (hu : u ∈ dirichletSpace V Ω) (hu_ne : u ≠ 0) :
    (capRadiusS ω μ p s Ω)⁻¹ ≤ pEnergy ω p u / (lpNorm μ Ω (p * s.conjExponent) u) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs' : 1 < s.conjExponent := (Real.HolderConjugate.conjExponent hs).symm.lt
  have hps' : 0 < p * s.conjExponent := mul_pos hp0 (zero_lt_one.trans hs')
  obtain ⟨x, hx, hux⟩ := exists_mem_ne_zero_of_dirichletSpace hu hu_ne
  have hquot_pos : 0 < (lpNorm μ Ω (p * s.conjExponent) u) ^ p / pEnergy ω p u :=
    div_pos (Real.rpow_pos_of_pos (lpNorm_pos_of_ne_zero hps' (fun y _ ↦ hμ y) ⟨x, hx, hux⟩) p)
      (pEnergy_pos_of_ne_zero hG hω hp0 hu hu_ne)
  have hle : (lpNorm μ Ω (p * s.conjExponent) u) ^ p / pEnergy ω p u ≤ capRadiusS ω μ p s Ω := by
    rw [capRadiusS_def]
    exact le_csSup (capRadiusS_bddAbove hG hω (fun y _ ↦ (hμ y).le) hp hs ⟨x, hx⟩)
      ⟨u, hu, hu_ne, rfl⟩
  have hinv := inv_anti₀ hquot_pos hle; rwa [inv_div] at hinv

/-- Upper bound criterion for `capRadiusS` from a Sobolev-type inequality on
`dirichletSpace V Ω`. -/
theorem capRadiusS_le_of_forall {ω : V → V → ℝ} (hω : ∀ x y, 0 ≤ ω x y) (μ : V → ℝ)
    (p s : ℝ) (Ω : Finset V) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u ∈ dirichletSpace V Ω, u ≠ 0 →
      (lpNorm μ Ω (p * s.conjExponent) u) ^ p ≤ C * pEnergy ω p u) :
    capRadiusS ω μ p s Ω ≤ C := by
  rw [capRadiusS_def]
  refine Real.sSup_le (fun r ⟨u, hu, hu_ne, hr⟩ ↦ ?_) hC0
  rcases eq_or_lt_of_le (pEnergy_nonneg hω p u) with h0 | hpos
  · rw [hr, ← h0, div_zero]; exact hC0
  · exact hr ▸ (div_le_iff₀ hpos).mpr (hC u hu hu_ne)

end PointCapacityAndRadii

/-! ### Dirichlet Problem and Intrinsic Capacitary Lyapunov Inequalities -/

section DirichletProblemAndLyapunov

variable {V : Type*}

/-- Predicate stating that `u` solves the discrete $p$-Laplacian Dirichlet problem
`-Δ_p^ω u(x) = w(x) |u(x)|^{p-2} u(x)` on `Ω` with `u = 0` outside `Ω`. -/
def IsDirichletSol (G : SimpleGraph V) [G.LocallyFinite] (ω : V → V → ℝ) (μ : V → ℝ)
    (p : ℝ) (Ω : Finset V) (w u : V → ℝ) : Prop :=
  u ∈ dirichletSpace V Ω ∧
    ∀ x ∈ Ω, -G.pLaplacian ω μ p u x = w x * (|u x| ^ (p - 2) * u x)

lemma isDirichletSol_def (G : SimpleGraph V) [G.LocallyFinite] (ω : V → V → ℝ) (μ : V → ℝ)
    (p : ℝ) (Ω : Finset V) (w u : V → ℝ) :
    IsDirichletSol G ω μ p Ω w u =
      (u ∈ dirichletSpace V Ω ∧
        ∀ x ∈ Ω, -G.pLaplacian ω μ p u x = w x * (|u x| ^ (p - 2) * u x)) := by rfl

@[simp, grind =]
lemma isDirichletSol_iff (G : SimpleGraph V) [G.LocallyFinite] (ω : V → V → ℝ) (μ : V → ℝ)
    (p : ℝ) (Ω : Finset V) (w u : V → ℝ) :
    IsDirichletSol G ω μ p Ω w u ↔
      u ∈ dirichletSpace V Ω ∧
        ∀ x ∈ Ω, -G.pLaplacian ω μ p u x = w x * (|u x| ^ (p - 2) * u x) := Iff.rfl

/-- Energy identity `E_p(u) = ∑_{x ∈ Ω} μ(x) w(x) |u(x)|^p` for any Dirichlet solution `u`. -/
theorem pEnergy_eq_sum_of_isDirichletSol {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {p : ℝ}
    (hp : 1 < p) {Ω : Finset V} {w u : V → ℝ} (hsol : IsDirichletSol G ω μ p Ω w u) :
    pEnergy ω p u = ∑ x ∈ Ω, μ x * w x * |u x| ^ p := by
  rw [isDirichletSol_iff] at hsol; rcases hsol with ⟨hu, hpde⟩
  rw [← pLaplacian_integration_by_parts_self hω hμ hp hu, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [show -(μ x * G.pLaplacian ω μ p u x * u x) = μ x * (-G.pLaplacian ω μ p u x) * u x by
      ring, hpde x hx, mul_assoc, mul_assoc, abs_rpow_sub_two_mul_self_mul hp, ← mul_assoc]

private lemma pEnergy_le_sum_posPart_of_isDirichletSol {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {p : ℝ}
    (hp : 1 < p) {Ω : Finset V} {w u : V → ℝ} (hsol : IsDirichletSol G ω μ p Ω w u) :
    pEnergy ω p u ≤ ∑ x ∈ Ω, μ x * posPart (w x) * |u x| ^ p := by
  rw [pEnergy_eq_sum_of_isDirichletSol hω hμ hp hsol]
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_posPart (w x)) (hμ x).le) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Capacitary $\ell^1$-Lyapunov inequality: any nontrivial solution `u` of the Dirichlet problem
with potential `w` satisfies `(capRadius ω p Ω)⁻¹ ≤ ‖w₊‖_{ℓ^1(Ω, μ)}`. -/
theorem lyapunov_capRadius [Infinite V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {p : ℝ}
    (hp : 1 < p) {Ω : Finset V} (hΩ : Ω.Nonempty) {w u : V → ℝ}
    (hsol : IsDirichletSol G ω μ p Ω w u) (hu_ne : u ≠ 0) :
    (capRadius ω p Ω)⁻¹ ≤ lpNorm μ Ω 1 (fun x ↦ posPart (w x)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu : u ∈ dirichletSpace V Ω := (isDirichletSol_iff G ω μ p Ω w u).mp hsol |>.1
  obtain ⟨x₀, hx₀, hmax⟩ := exists_abs_eq_linftyNorm hΩ u
  obtain ⟨x₁, hx₁, hux₁⟩ := exists_mem_ne_zero_of_dirichletSpace hu hu_ne
  have hlinf_pos : 0 < linftyNorm Ω u := lt_of_lt_of_le (abs_pos.mpr hux₁) (abs_le_linftyNorm hx₁)
  have hsum_le : ∑ x ∈ Ω, μ x * posPart (w x) * |u x| ^ p ≤
      lpNorm μ Ω 1 (fun x ↦ posPart (w x)) * (linftyNorm Ω u) ^ p := by
    have h2 : lpNorm μ Ω 1 (fun x ↦ posPart (w x)) = ∑ x ∈ Ω, μ x * posPart (w x) := by
      rw [lpNorm_def, one_div_one, Real.rpow_one]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [abs_of_nonneg (posPart_nonneg _), Real.rpow_one]
    rw [h2, Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (abs_le_linftyNorm hx) hp0.le)
      (mul_nonneg (hμ x).le (posPart_nonneg _))
  have hdiv_le : pEnergy ω p u / (linftyNorm Ω u) ^ p ≤ lpNorm μ Ω 1 (fun x ↦ posPart (w x)) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hlinf_pos p)).mpr
      ((pEnergy_le_sum_posPart_of_isDirichletSol hω hμ hp hsol).trans hsum_le)
  have hcap := (inv_capRadius_le_pointCap hG hω hp hx₀).trans
    (pointCap_le_div hω.nonneg hp0.ne' hu (abs_pos.mp (hmax ▸ hlinf_pos)))
  rw [hmax] at hcap; exact hcap.trans hdiv_le

/-- Capacitary $\ell^s$-Lyapunov inequality: for `1 < s`, any nontrivial solution `u` of the
Dirichlet problem with potential `w` satisfies `(capRadiusS ω μ p s Ω)⁻¹ ≤ ‖w₊‖_{ℓ^s(Ω, μ)}`. -/
theorem lyapunov_capRadiusS [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {p s : ℝ} (hp : 1 < p) (hs : 1 < s) {Ω : Finset V}
    {w u : V → ℝ} (hsol : IsDirichletSol G ω μ p Ω w u) (hu_ne : u ≠ 0) :
    (capRadiusS ω μ p s Ω)⁻¹ ≤ lpNorm μ Ω s (fun x ↦ posPart (w x)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs' : 1 < s.conjExponent := (Real.HolderConjugate.conjExponent hs).symm.lt
  have hps' : 0 < p * s.conjExponent := mul_pos hp0 (zero_lt_one.trans hs')
  have hu : u ∈ dirichletSpace V Ω := (isDirichletSol_iff G ω μ p Ω w u).mp hsol |>.1
  have hnorm_pos : 0 < (lpNorm μ Ω (p * s.conjExponent) u) ^ p :=
    Real.rpow_pos_of_pos (lpNorm_pos_of_ne_zero hps' (fun x _ ↦ hμ x)
      (exists_mem_ne_zero_of_dirichletSpace hu hu_ne)) p
  have hconj_eq : lpNorm μ Ω s.conjExponent (fun x ↦ |u x| ^ p) =
      (lpNorm μ Ω (p * s.conjExponent) u) ^ p := by
    rw [lpNorm_rpow_p_eq_sum (fun x _ ↦ (hμ x).le) hp0 hs, lpNorm_def]
    exact congrArg (· ^ (1 / s.conjExponent)) (Finset.sum_congr rfl fun x _ ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), ← Real.rpow_mul (abs_nonneg _)])
  have hdiv_le : pEnergy ω p u / (lpNorm μ Ω (p * s.conjExponent) u) ^ p ≤
      lpNorm μ Ω s (fun x ↦ posPart (w x)) := (div_le_iff₀ hnorm_pos).mpr <|
    calc pEnergy ω p u ≤ ∑ x ∈ Ω, μ x * posPart (w x) * |u x| ^ p :=
          pEnergy_le_sum_posPart_of_isDirichletSol hω hμ hp hsol
      _ ≤ lpNorm μ Ω s (fun x ↦ posPart (w x)) *
            lpNorm μ Ω s.conjExponent (fun x ↦ |u x| ^ p) :=
          sum_mul_le_lpNorm_mul (A := Ω) hs (fun x ↦ (hμ x).le)
            (fun x _ ↦ posPart_nonneg _) (fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      _ = lpNorm μ Ω s (fun x ↦ posPart (w x)) * (lpNorm μ Ω (p * s.conjExponent) u) ^ p := by
          rw [hconj_eq]
  exact (inv_capRadiusS_le hG hω hμ hp hs hu hu_ne).trans hdiv_le

/-- Intrinsic capacitary Lyapunov-type inequalities: if the Dirichlet problem on a nonempty finite
set `Ω` admits a nontrivial solution `u`, then `(capRadius ω p Ω)⁻¹ ≤ ‖w₊‖_{ℓ^1(Ω, μ)}` and, for
every `1 < s`, `(capRadiusS ω μ p s Ω)⁻¹ ≤ ‖w₊‖_{ℓ^s(Ω, μ)}`. -/
theorem thm_cap_lyap [Infinite V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {ω : V → V → ℝ} (hω : IsEdgeWeight G ω) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {p : ℝ}
    (hp : 1 < p) {Ω : Finset V} (hΩ : Ω.Nonempty) {w u : V → ℝ}
    (hsol : IsDirichletSol G ω μ p Ω w u) (hu_ne : u ≠ 0) :
    (capRadius ω p Ω)⁻¹ ≤ lpNorm μ Ω 1 (fun x ↦ posPart (w x)) ∧
      ∀ s : ℝ, 1 < s → (capRadiusS ω μ p s Ω)⁻¹ ≤ lpNorm μ Ω s (fun x ↦ posPart (w x)) :=
  ⟨lyapunov_capRadius hG hω hμ hp hΩ hsol hu_ne,
    fun _ hs ↦ lyapunov_capRadiusS hG hω hμ hp hs hsol hu_ne⟩

end DirichletProblemAndLyapunov

end Papers.arxiv_2607_08405
