module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supreeti Kamilya, Jarkko Kari, Katariina
   Paturi, "Minimality, transitivity and sensitivity of non-uniform cellular automata",
   arXiv:2605.22762, https://arxiv.org/abs/2605.22762. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22762.Defs

/-!
# Sensitivity of Transitive NUCAs with Recurrent Rule Distributions

This module formalizes Section 5 of `arXiv:2605.22762` (*Minimality, transitivity and sensitivity
of non-uniform cellular automata* by Supreeti Kamilya, Jarkko Kari, and Katariina Paturi),
proving that every topologically transitive non-uniform cellular automaton on $\mathbb{Z}^d$
($d \ge 1$) with a spatially recurrent rule distribution is sensitive to initial conditions:

1. **Finite boxes and light-cone locality**:
   `boxDomain d R` representing $[-R, R]^d \subseteq \mathbb{Z}^d$, the light-cone locality theorem
   `fullMap_iterate_eq_of_eq_on_boxDomain` showing that `A.fullMap^[t] c z` depends only on the
   restriction of `c` to `z + [-tr, tr]^d`, and the shift-invariance lemma
   `fullMap_iterate_eq_shiftConfig_of_rule_shift_eq` across matching rule blocks.
2. **Transitivity implies sensitivity for recurrent rule distributions**:
   `isCylinderSensitive_of_isRecurrent_of_isTopologicallyTransitive`,
   `isSensitive_globalMap_of_isRecurrent_of_isTopologicallyTransitive`,
   `isSensitive_fullMap_of_isRecurrent_of_isTopologicallyTransitive`, the full-cylinder
   formulation `isFullCylinderSensitive_of_isRecurrent_of_isTopologicallyTransitive`, and the
   uniform CA specialization `isSensitive_fullMap_of_isUniformCA_of_isTopologicallyTransitive`.
3. **Concrete non-vacuity witnesses**:
   Both the 1D uniform left shift `leftShiftNUCA` and the strictly non-uniform 2-periodic
   1D shift-toggle `altShiftNUCA` on `Bool`, showing joint satisfiability of all hypotheses
   (`recurrent_sensitivity_nonvacuity`).

## Main declarations

- `Papers.arxiv_2605_22762.boxDomain`, `Papers.arxiv_2605_22762.mem_boxDomain_iff`:
  finite lattice cube $[-R, R]^d \subseteq \mathbb{Z}^d$.
- `Papers.arxiv_2605_22762.fullMap_iterate_eq_of_eq_on_boxDomain`: light-cone locality.
- `Papers.arxiv_2605_22762.fullMap_iterate_eq_shiftConfig_of_rule_shift_eq`:
  shift-invariance on matching rule blocks.
- `Papers.arxiv_2605_22762.isCylinderSensitive_of_isRecurrent_of_isTopologicallyTransitive`,
  `Papers.arxiv_2605_22762.isSensitive_globalMap_of_isRecurrent_of_isTopologicallyTransitive`,
  `Papers.arxiv_2605_22762.isSensitive_fullMap_of_isRecurrent_of_isTopologicallyTransitive`:
  main sensitivity theorems for transitive NUCAs with recurrent rule distributions.
- `Papers.arxiv_2605_22762.leftShiftNUCA`, `Papers.arxiv_2605_22762.altShiftNUCA`,
  `Papers.arxiv_2605_22762.recurrent_sensitivity_nonvacuity`:
  concrete 1D witnesses on `Bool`.

## Source correspondence

Corresponds to Section 5 (`Recurrent rule distributions`, Theorem at lines 463–519) of
`main.tex` (arXiv:2605.22762), together with the uniform CA
classical implication recalled in Section 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_22762

open Filter Function Set TopologicalSpace
open scoped Topology

/-! ### 1. Finite boxes and light-cone locality -/

section BoxAndLocality

/-- The finite $d$-dimensional cube $[-R, R]^d \subseteq \mathbb{Z}^d$. -/
def boxDomain (d R : ℕ) : Finset (Cell d) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)

/-- Definitional unfolding of `boxDomain`. -/
lemma boxDomain_def (d R : ℕ) :
    boxDomain d R = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ) := rfl

/-- Membership characterization for `boxDomain`. -/
@[simp, grind =]
lemma mem_boxDomain_iff {d R : ℕ} {x : Cell d} :
    x ∈ boxDomain d R ↔ ∀ i : Fin d, (x i).natAbs ≤ R := by
  simp only [boxDomain, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun i ↦ by omega

/-- The origin `0 : Cell d` belongs to every `boxDomain d R`. -/
lemma zero_mem_boxDomain (d R : ℕ) : (0 : Cell d) ∈ boxDomain d R :=
  mem_boxDomain_iff.mpr fun _ ↦ by simp

/-- Monotonicity of `boxDomain` in the side radius `R`. -/
lemma boxDomain_mono {d R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) : boxDomain d R₁ ⊆ boxDomain d R₂ :=
  fun _ hx ↦ mem_boxDomain_iff.mpr fun i ↦ (mem_boxDomain_iff.mp hx i).trans hR

/-- Triangle bound for addition in `boxDomain`. -/
lemma add_mem_boxDomain {d R₁ R₂ : ℕ} {u v : Cell d} (hu : u ∈ boxDomain d R₁)
    (hv : v ∈ boxDomain d R₂) : u + v ∈ boxDomain d (R₁ + R₂) := by
  refine mem_boxDomain_iff.mpr fun i ↦ ?_
  have h1 := mem_boxDomain_iff.mp hu i
  have h2 := mem_boxDomain_iff.mp hv i
  exact (Int.natAbs_add_le (u i) (v i)).trans (Nat.add_le_add h1 h2)

/-- Light-cone locality for `A.fullMap`: if two full configurations `c, e : Cell d → α` agree on
`z + boxDomain d (t * r)`, where `r` bounds all rule neighborhoods of `A`, then
`A.fullMap^[t] c z = A.fullMap^[t] e z`. -/
theorem fullMap_iterate_eq_of_eq_on_boxDomain {α : Type*} {d : ℕ}
    (A : SubsetNUCA α d Set.univ) (r : ℕ)
    (hr : ∀ x : ↥(Set.univ : Set (Cell d)), ∀ n ∈ (A.dist x).neighborhood,
      ∀ i : Fin d, (n i).natAbs ≤ r)
    (t : ℕ) (z : Cell d) {c e : Cell d → α}
    (hce : ∀ y ∈ boxDomain d (t * r), c (y + z) = e (y + z)) :
    A.fullMap^[t] c z = A.fullMap^[t] e z := by
  induction t generalizing z with
  | zero =>
    have h0 := hce 0 (zero_mem_boxDomain d (0 * r))
    simpa only [Function.iterate_zero_apply, zero_add] using h0
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      A.fullMap_apply, A.fullMap_apply]
    refine congrArg (A.dist ⟨z, trivial⟩).rule (funext fun n ↦ ih (z + n.1) fun y hy ↦ ?_)
    have hn : n.1 ∈ boxDomain d r := mem_boxDomain_iff.mpr (hr ⟨z, trivial⟩ n.1 n.2)
    have hyn : y + n.1 ∈ boxDomain d ((t + 1) * r) := by
      simpa only [Nat.add_mul, Nat.one_mul] using add_mem_boxDomain hy hn
    simpa only [add_right_comm, add_assoc] using hce (y + n.1) hyn

/-- Shift-invariance on matching rule blocks: if the rule distribution of `A` agrees with its
`m`-shift on `boxDomain d (n * r)`, then for every `t ≤ n` and `u ∈ boxDomain d ((n - t) * r)`,
`A.fullMap^[t] e (u + m) = A.fullMap^[t] (shiftConfig m e) u`. -/
theorem fullMap_iterate_eq_shiftConfig_of_rule_shift_eq {α : Type*} {d : ℕ}
    (A : SubsetNUCA α d Set.univ) (r : ℕ)
    (hr : ∀ x : ↥(Set.univ : Set (Cell d)), ∀ n ∈ (A.dist x).neighborhood,
      ∀ i : Fin d, (n i).natAbs ≤ r)
    (n : ℕ) (m : Cell d)
    (hθ : ∀ y ∈ boxDomain d (n * r), A.dist ⟨y + m, trivial⟩ = A.dist ⟨y, trivial⟩)
    (e : Cell d → α) {t : ℕ} (ht : t ≤ n) {u : Cell d} (hu : u ∈ boxDomain d ((n - t) * r)) :
    A.fullMap^[t] e (u + m) = A.fullMap^[t] (shiftConfig m e) u := by
  induction t generalizing u with
  | zero =>
    simp only [Function.iterate_zero_apply, shiftConfig_apply]
  | succ t ih =>
    have ht_le : t ≤ n := Nat.le_of_succ_le ht
    have hu_big : u ∈ boxDomain d (n * r) :=
      boxDomain_mono (Nat.mul_le_mul_right r (Nat.sub_le n (t + 1))) hu
    have hdist : A.dist ⟨u + m, trivial⟩ = A.dist ⟨u, trivial⟩ := hθ u hu_big
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      A.fullMap_apply, A.fullMap_apply, hdist]
    refine congrArg (A.dist ⟨u, trivial⟩).rule (funext fun v ↦ ?_)
    have hv : v.1 ∈ boxDomain d r := mem_boxDomain_iff.mpr (hr ⟨u, trivial⟩ v.1 v.2)
    have hsub : n - t = n - (t + 1) + 1 := by omega
    have huv : u + v.1 ∈ boxDomain d ((n - t) * r) := by
      rw [hsub, Nat.add_mul, Nat.one_mul]
      exact add_mem_boxDomain hu hv
    simpa only [add_right_comm] using ih ht_le huv

/-- Specialization of `fullMap_iterate_eq_shiftConfig_of_rule_shift_eq` at `u = 0`. -/
theorem fullMap_iterate_at_eq_shiftConfig_zero {α : Type*} {d : ℕ}
    (A : SubsetNUCA α d Set.univ) (r : ℕ)
    (hr : ∀ x : ↥(Set.univ : Set (Cell d)), ∀ n ∈ (A.dist x).neighborhood,
      ∀ i : Fin d, (n i).natAbs ≤ r)
    (n : ℕ) (m : Cell d)
    (hθ : ∀ y ∈ boxDomain d (n * r), A.dist ⟨y + m, trivial⟩ = A.dist ⟨y, trivial⟩)
    (e : Cell d → α) {t : ℕ} (ht : t ≤ n) :
    A.fullMap^[t] e m = A.fullMap^[t] (shiftConfig m e) 0 := by
  simpa only [zero_add] using fullMap_iterate_eq_shiftConfig_of_rule_shift_eq
    A r hr n m hθ e ht (zero_mem_boxDomain d ((n - t) * r))

end BoxAndLocality

/-! ### 2. Metric equivalence bridge and Section 5 main theorem -/

section RecurrentSensitivity

attribute [local instance] configMetricSpace fullConfigMetricSpace

/-- The canonical identification `(↥Set.univ → α) ≃ᵤ (Cell d → α)` is a uniform equivalence
between `configMetricSpace α Set.univ` and `fullConfigMetricSpace α d`. -/
noncomputable def fullDomainConfigUniformEquiv (α : Type*) (d : ℕ) [TopologicalSpace α]
    [DiscreteTopology α] :
    (↥(Set.univ : Set (Cell d)) → α) ≃ᵤ (Cell d → α) where
  toEquiv := (fullDomainConfigEquiv α d).toEquiv
  uniformContinuous_toFun := by
    have hsymm : Isometry (fullDomainConfigEquiv α d).symm := fun _ _ ↦ rfl
    have hisom : Isometry (fullDomainConfigEquiv α d) := fun c e ↦ by
      have h := hsymm (fullDomainConfigEquiv α d c) (fullDomainConfigEquiv α d e)
      simpa only [Homeomorph.symm_apply_apply] using h.symm
    exact hisom.uniformContinuous
  uniformContinuous_invFun := by
    have hsymm : Isometry (fullDomainConfigEquiv α d).symm := fun _ _ ↦ rfl
    exact hsymm.uniformContinuous

/-- Metric sensitivity for `A.globalMap` (under `configMetricSpace α Set.univ`) is equivalent to
metric sensitivity for `A.fullMap` (under `fullConfigMetricSpace α d`). -/
theorem isSensitive_globalMap_iff_fullMap {α : Type*} {d : ℕ} [TopologicalSpace α]
    [DiscreteTopology α] (A : SubsetNUCA α d Set.univ) :
    Dynamics.IsSensitive A.globalMap ↔ Dynamics.IsSensitive A.fullMap :=
  Dynamics.isSensitive_iff_of_uniformEquiv
    (e := fullDomainConfigUniformEquiv α d) A.semiconj_fullDomainConfigEquiv

/-- Equivalence between `IsCylinderSensitive A.globalMap` and full-cylinder sensitivity for
`A.fullMap` on `Cell d → α`. -/
theorem isCylinderSensitive_globalMap_iff_fullCylinder {α : Type*} {d : ℕ} [TopologicalSpace α]
    (A : SubsetNUCA α d Set.univ) :
    IsCylinderSensitive A.globalMap ↔
      ∃ E : Finset (Cell d), ∀ (c : Cell d → α) (D : Finset (Cell d)),
        ∃ e ∈ fullCylinder c (D : Set (Cell d)), ∃ r : ℕ,
          A.fullMap^[r] e ∉ fullCylinder (A.fullMap^[r] c) (E : Set (Cell d)) := by
  constructor
  · rintro ⟨E, -, hE⟩
    refine ⟨E, fun c D ↦ ?_⟩
    obtain ⟨e₀, he₀, r, hr⟩ := hE ((fullDomainConfigEquiv α d).symm c) D (Set.subset_univ _)
    refine ⟨fullDomainConfigEquiv α d e₀, mem_fullCylinder_iff.mpr fun x hx ↦ ?_, r, fun hnot ↦
      hr (mem_cylinder_iff.mpr fun y hy ↦ ?_)⟩
    · simpa only [fullDomainConfigEquiv_apply, fullDomainConfigEquiv_symm_apply] using
        mem_cylinder_iff.mp he₀ ⟨x, trivial⟩ hx
    · have h1 := mem_fullCylinder_iff.mp hnot y.1 hy
      have hconj1 := congrArg (fun f : Cell d → α ↦ f y.1)
        (A.semiconj_fullDomainConfigEquiv.iterate_right r e₀)
      have hconj2 := congrArg (fun f : Cell d → α ↦ f y.1)
        (A.semiconj_fullDomainConfigEquiv.iterate_right r ((fullDomainConfigEquiv α d).symm c))
      rw [Homeomorph.apply_symm_apply] at hconj2
      have h2 := hconj1.trans (h1.trans hconj2.symm)
      simpa only [fullDomainConfigEquiv_apply] using h2
  · rintro ⟨E, hE⟩
    refine ⟨E, Set.subset_univ _, fun c D _ ↦ ?_⟩
    obtain ⟨e, he, r, hr⟩ := hE (fullDomainConfigEquiv α d c) D
    refine ⟨(fullDomainConfigEquiv α d).symm e, mem_cylinder_iff.mpr fun x hx ↦ ?_, r,
      fun hnot ↦ hr (mem_fullCylinder_iff.mpr fun x hx ↦ ?_)⟩
    · simpa only [fullDomainConfigEquiv_symm_apply, fullDomainConfigEquiv_apply] using
        mem_fullCylinder_iff.mp he x.1 hx
    · have h1 := mem_cylinder_iff.mp hnot ⟨x, trivial⟩ hx
      have hconj1 := congrArg (fun f : Cell d → α ↦ f x)
        (A.semiconj_fullDomainConfigEquiv.iterate_right r ((fullDomainConfigEquiv α d).symm e))
      have hconj2 := congrArg (fun f : Cell d → α ↦ f x)
        (A.semiconj_fullDomainConfigEquiv.iterate_right r c)
      rw [Homeomorph.apply_symm_apply] at hconj1
      exact hconj1.symm.trans ((by simpa only [fullDomainConfigEquiv_apply] using h1 :
        fullDomainConfigEquiv α d (A.globalMap^[r] ((fullDomainConfigEquiv α d).symm e)) x =
          fullDomainConfigEquiv α d (A.globalMap^[r] c) x).trans hconj2)

private lemma iterate_mul_apply_eq_self {α : Type*} {d : ℕ} (H : (Cell d → α) → (Cell d → α))
    (n : ℕ) (z : Cell d) (hper : ∀ f : Cell d → α, H^[n] f z = f z)
    (q : ℕ) (f : Cell d → α) :
    H^[n * q] f z = f z := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hper, ih]

private lemma iterate_mod_apply_eq {α : Type*} {d : ℕ} (H : (Cell d → α) → (Cell d → α))
    (n : ℕ) (z : Cell d) (hper : ∀ f : Cell d → α, H^[n] f z = f z)
    (k : ℕ) (f : Cell d → α) :
    H^[k] f z = H^[k % n] f z := by
  have hk : n * (k / n) + k % n = k := Nat.div_add_mod k n
  conv_lhs => rw [← hk, Function.iterate_add_apply]
  exact iterate_mul_apply_eq_self H n z hper (k / n) (H^[k % n] f)

/-- Every topologically transitive NUCA on $\mathbb{Z}^d$ ($d \ge 1$) with a recurrent rule
distribution is cylinder-sensitive (`IsCylinderSensitive A.globalMap`). -/
theorem isCylinderSensitive_of_isRecurrent_of_isTopologicallyTransitive
    {α : Type*} {d : ℕ} [NeZero d] [TopologicalSpace α] [DiscreteTopology α] [Nontrivial α]
    {A : SubsetNUCA α d Set.univ} (hrec : A.IsRecurrent)
    (htr : Dynamics.IsTopologicallyTransitive A.globalMap) :
    IsCylinderSensitive A.globalMap := by
  classical
  by_contra hnsens
  rw [isCylinderSensitive_iff] at hnsens
  push Not at hnsens
  obtain ⟨c₀, D, -, hc₀⟩ := hnsens ({0} : Finset (Cell d)) (Set.subset_univ _)
  let c : Cell d → α := fullDomainConfigEquiv α d c₀
  have hstab : ∀ e ∈ fullCylinder c (D : Set (Cell d)), ∀ t : ℕ,
      A.fullMap^[t] e 0 = A.fullMap^[t] c 0 := by
    intro e he t
    have he₀ : (fullDomainConfigEquiv α d).symm e ∈ cylinder c₀ (D : Set (Cell d)) := by
      rw [mem_cylinder_iff]
      intro x hx
      simpa only [c, fullDomainConfigEquiv_symm_apply, fullDomainConfigEquiv_apply] using
        mem_fullCylinder_iff.mp he x.1 hx
    have h0 := mem_cylinder_iff.mp (hc₀ ((fullDomainConfigEquiv α d).symm e) he₀ t) ⟨0, trivial⟩
      (Finset.mem_coe.mpr (Finset.mem_singleton_self 0))
    have hconj := A.semiconj_fullDomainConfigEquiv.iterate_right t
    have h1 := congrArg (fun g : Cell d → α ↦ g 0)
      (hconj ((fullDomainConfigEquiv α d).symm e))
    have h2 := congrArg (fun g : Cell d → α ↦ g 0) (hconj c₀)
    simpa only [Homeomorph.apply_symm_apply, fullDomainConfigEquiv_apply, c] using
      h1.symm.trans (h0.trans h2)
  obtain ⟨e₁₀, he₁₀, n, hn_pos, hn_ret⟩ :=
    exists_pos_mem_cylinder_iterate_of_isTopologicallyTransitive
      (infinite_univ_cell (d := d)) htr c₀ D
  let e₁ : Cell d → α := fullDomainConfigEquiv α d e₁₀
  have he₁_cyl : e₁ ∈ fullCylinder c (D : Set (Cell d)) := by
    rw [mem_fullCylinder_iff]
    intro x hx
    simpa only [e₁, c, fullDomainConfigEquiv_apply] using mem_cylinder_iff.mp he₁₀ ⟨x, trivial⟩ hx
  have hret_cyl : A.fullMap^[n] e₁ ∈ fullCylinder c (D : Set (Cell d)) := by
    rw [mem_fullCylinder_iff]
    intro x hx
    have hconj := congrArg (fun g : Cell d → α ↦ g x)
      (A.semiconj_fullDomainConfigEquiv.iterate_right n e₁₀)
    have hmem := mem_cylinder_iff.mp hn_ret ⟨x, trivial⟩ hx
    simpa only [e₁, c, fullDomainConfigEquiv_apply] using hconj.symm.trans hmem
  have hc_per : ∀ t : ℕ, A.fullMap^[n + t] c 0 = A.fullMap^[t] c 0 := by
    intro t
    have h1 := hstab e₁ he₁_cyl (n + t)
    have h2 := hstab (A.fullMap^[n] e₁) hret_cyl t
    rw [← Function.iterate_add_apply, add_comm t n] at h2
    exact h1.symm.trans h2
  obtain ⟨r, -, hr⟩ := A.exists_uniform_radius
  have h0_per : ∀ e : Cell d → α, A.fullMap^[n] e 0 = e 0 := by
    intro e
    obtain ⟨k, y, ⟨x₀, hx₀, rfl⟩, hy⟩ := (isTopologicallyTransitive_iff_cylinder.mp htr)
      c₀ ((fullDomainConfigEquiv α d).symm e) D (boxDomain d (n * r))
      (Set.subset_univ _) (Set.subset_univ _)
    let x : Cell d → α := fullDomainConfigEquiv α d x₀
    have hx_cyl : x ∈ fullCylinder c (D : Set (Cell d)) := by
      rw [mem_fullCylinder_iff]
      intro z hz
      simpa only [x, c, fullDomainConfigEquiv_apply] using mem_cylinder_iff.mp hx₀ ⟨z, trivial⟩ hz
    have hkx_box : ∀ z ∈ boxDomain d (n * r), (A.fullMap^[k] x) z = e z := by
      intro z hz
      have hconj := congrArg (fun g : Cell d → α ↦ g z)
        (A.semiconj_fullDomainConfigEquiv.iterate_right k x₀)
      have hmem := mem_cylinder_iff.mp hy ⟨z, trivial⟩ (Finset.mem_coe.mpr hz)
      simpa only [x, fullDomainConfigEquiv_apply, fullDomainConfigEquiv_symm_apply] using
        hconj.symm.trans hmem
    have hloc := fullMap_iterate_eq_of_eq_on_boxDomain A r hr n 0
      (fun z hz ↦ by simpa only [add_zero] using hkx_box z hz)
    have hkx0 : (A.fullMap^[k] x) 0 = e 0 := hkx_box 0 (zero_mem_boxDomain d (n * r))
    rw [← Function.iterate_add_apply] at hloc
    rw [← hloc, hstab x hx_cyl (n + k), hc_per k, ← hstab x hx_cyl k, hkx0]
  obtain ⟨m, hm_ne, hm_rec⟩ := (SubsetNUCA.isRecurrent_iff.mp hrec) (boxDomain d (n * r))
  have hm_per : ∀ f : Cell d → α, A.fullMap^[n] f m = f m := by
    intro f
    have hshift := fullMap_iterate_at_eq_shiftConfig_zero A r hr n m hm_rec f (le_refl n)
    rw [hshift, h0_per (shiftConfig m f), shiftConfig_apply, zero_add]
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let u₀ : Cell d → α := fun _ ↦ a
  let c' : Cell d → α := fun z ↦ if z = 0 then a else b
  let D' : Finset (Cell d) := boxDomain d (n * r) ∪ (boxDomain d (n * r)).image (· + m)
  obtain ⟨t, y, ⟨g₀, hg₀, rfl⟩, hy_end⟩ := (isTopologicallyTransitive_iff_cylinder.mp htr)
    ((fullDomainConfigEquiv α d).symm u₀) ((fullDomainConfigEquiv α d).symm c')
    D' ({0, m} : Finset (Cell d)) (Set.subset_univ _) (Set.subset_univ _)
  let g : Cell d → α := fullDomainConfigEquiv α d g₀
  have hg_D' : ∀ z ∈ D', g z = a := by
    intro z hz
    have hmem := mem_cylinder_iff.mp hg₀ ⟨z, trivial⟩ (Finset.mem_coe.mpr hz)
    simpa only [g, fullDomainConfigEquiv_apply, fullDomainConfigEquiv_symm_apply, u₀] using hmem
  have hsmall : ∀ s ≤ n, A.fullMap^[s] g m = A.fullMap^[s] g 0 := by
    intro s hs
    rw [fullMap_iterate_at_eq_shiftConfig_zero A r hr n m hm_rec g hs]
    refine fullMap_iterate_eq_of_eq_on_boxDomain A r hr s 0 fun z hz ↦ ?_
    have hz_big : z ∈ boxDomain d (n * r) :=
      boxDomain_mono (Nat.mul_le_mul_right r hs) hz
    have hz_mem : z ∈ D' := Finset.mem_union_left _ hz_big
    have hzm_mem : z + m ∈ D' :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz_big)
    rw [add_zero, shiftConfig_apply, hg_D' (z + m) hzm_mem, hg_D' z hz_mem]
  have heq_t : A.fullMap^[t] g m = A.fullMap^[t] g 0 := by
    rw [iterate_mod_apply_eq A.fullMap n m hm_per t g,
      iterate_mod_apply_eq A.fullMap n 0 h0_per t g]
    exact hsmall (t % n) (Nat.mod_lt t hn_pos).le
  have hconj := A.semiconj_fullDomainConfigEquiv.iterate_right t g₀
  have hgt0 : (A.fullMap^[t] g) 0 = a := by
    have h0 := mem_cylinder_iff.mp hy_end ⟨0, trivial⟩ (by simp)
    have hc0 := congrArg (fun f : Cell d → α ↦ f 0) hconj
    have hc'0 : c' 0 = a := ite_eq_left rfl
    rw [fullDomainConfigEquiv_symm_apply, hc'0] at h0
    simpa only [g, fullDomainConfigEquiv_apply] using hc0.symm.trans h0
  have hgtm : (A.fullMap^[t] g) m = b := by
    have hm := mem_cylinder_iff.mp hy_end ⟨m, trivial⟩ (by simp)
    have hcm := congrArg (fun f : Cell d → α ↦ f m) hconj
    have hc'm : c' m = b := ite_eq_right hm_ne
    rw [fullDomainConfigEquiv_symm_apply, hc'm] at hm
    simpa only [g, fullDomainConfigEquiv_apply] using hcm.symm.trans hm
  exact hab (hgt0.symm.trans (heq_t.symm.trans hgtm))

/-- Every topologically transitive NUCA on $\mathbb{Z}^d$ ($d \ge 1$) with a recurrent rule
distribution is cylinder-sensitive in terms of `fullCylinder` on `Cell d → α`. -/
theorem isFullCylinderSensitive_of_isRecurrent_of_isTopologicallyTransitive
    {α : Type*} {d : ℕ} [NeZero d] [TopologicalSpace α] [DiscreteTopology α] [Nontrivial α]
    {A : SubsetNUCA α d Set.univ} (hrec : A.IsRecurrent)
    (htr : Dynamics.IsTopologicallyTransitive A.fullMap) :
    ∃ E : Finset (Cell d), ∀ (c : Cell d → α) (D : Finset (Cell d)),
      ∃ e ∈ fullCylinder c (D : Set (Cell d)), ∃ r : ℕ,
        A.fullMap^[r] e ∉ fullCylinder (A.fullMap^[r] c) (E : Set (Cell d)) := by
  have htr_global : Dynamics.IsTopologicallyTransitive A.globalMap :=
    (isTopologicallyTransitive_iff_of_homeomorph A.semiconj_fullDomainConfigEquiv).mpr htr
  exact (isCylinderSensitive_globalMap_iff_fullCylinder A).mp
    (isCylinderSensitive_of_isRecurrent_of_isTopologicallyTransitive hrec htr_global)

/-- Main theorem (Section 5 of `arXiv:2605.22762`) for `A.globalMap`: every topologically
transitive NUCA on $\mathbb{Z}^d$ ($d \ge 1$) with a recurrent rule distribution is sensitive to
initial conditions under `configMetricSpace α Set.univ`. -/
theorem isSensitive_globalMap_of_isRecurrent_of_isTopologicallyTransitive
    {α : Type*} {d : ℕ} [NeZero d] [TopologicalSpace α] [DiscreteTopology α] [Nontrivial α]
    {A : SubsetNUCA α d Set.univ} (hrec : A.IsRecurrent)
    (htr : Dynamics.IsTopologicallyTransitive A.globalMap) :
    Dynamics.IsSensitive A.globalMap :=
  isSensitive_iff_isCylinderSensitive.mpr
    (isCylinderSensitive_of_isRecurrent_of_isTopologicallyTransitive hrec htr)

/-- Main theorem (Section 5 of `arXiv:2605.22762`) for `A.fullMap`: every topologically
transitive NUCA on $\mathbb{Z}^d$ ($d \ge 1$) with a recurrent rule distribution is sensitive to
initial conditions under `fullConfigMetricSpace α d`. -/
theorem isSensitive_fullMap_of_isRecurrent_of_isTopologicallyTransitive
    {α : Type*} {d : ℕ} [NeZero d] [TopologicalSpace α] [DiscreteTopology α] [Nontrivial α]
    {A : SubsetNUCA α d Set.univ} (hrec : A.IsRecurrent)
    (htr : Dynamics.IsTopologicallyTransitive A.fullMap) :
    Dynamics.IsSensitive A.fullMap := by
  have htr_global : Dynamics.IsTopologicallyTransitive A.globalMap :=
    (isTopologicallyTransitive_iff_of_homeomorph A.semiconj_fullDomainConfigEquiv).mpr htr
  exact (isSensitive_globalMap_iff_fullMap A).mp
    (isSensitive_globalMap_of_isRecurrent_of_isTopologicallyTransitive hrec htr_global)

/-- Every uniform cellular automaton in dimension $d \ge 1$ has a recurrent rule distribution. -/
theorem SubsetNUCA.IsUniformCA.isRecurrent {α : Type*} {d : ℕ} [NeZero d]
    {A : SubsetNUCA α d Set.univ} (hu : A.IsUniformCA) : A.IsRecurrent := by
  rw [SubsetNUCA.isRecurrent_iff, isRecurrentRuleDist_iff]
  intro _
  let x : Cell d := fun _ ↦ 1
  have hx : x ≠ 0 := by
    intro h0
    have h00 := congrFun h0 ⟨0, NeZero.pos d⟩
    simp [x] at h00
  exact ⟨x, hx, fun y _ ↦
    (SubsetNUCA.isUniformCA_iff.mp hu) (A.dist_mem ⟨y + x, trivial⟩) (A.dist_mem ⟨y, trivial⟩)⟩

/-- Classical Codenotti–Margara corollary: every topologically transitive uniform cellular automaton
on $\mathbb{Z}^d$ ($d \ge 1$) is sensitive to initial conditions. -/
theorem isSensitive_fullMap_of_isUniformCA_of_isTopologicallyTransitive
    {α : Type*} {d : ℕ} [NeZero d] [TopologicalSpace α] [DiscreteTopology α] [Nontrivial α]
    {A : SubsetNUCA α d Set.univ} (hu : A.IsUniformCA)
    (htr : Dynamics.IsTopologicallyTransitive A.fullMap) :
    Dynamics.IsSensitive A.fullMap :=
  isSensitive_fullMap_of_isRecurrent_of_isTopologicallyTransitive hu.isRecurrent htr

end RecurrentSensitivity

/-! ### 3. Concrete non-vacuity witnesses -/

section NonvacuityWitnesses

attribute [local instance] configMetricSpace fullConfigMetricSpace

/-- The 1D lattice cell at integer coordinate `k : ℤ`. -/
def cell1D (k : ℤ) : Cell 1 := fun _ ↦ k

/-- Coordinate evaluation of `cell1D`. -/
@[simp]
lemma cell1D_apply (k : ℤ) (i : Fin 1) : cell1D k i = k := rfl

private lemma cell1D_add (a b : ℤ) : cell1D a + cell1D b = cell1D (a + b) := by
  ext i; simp

/-- The 1D left-shift local rule on `Bool` reading the neighbor `cell1D 1`. -/
def shiftLeftRule : LocalRule Bool 1 where
  neighborhood := {cell1D 1}
  neighborhood_nonempty := Finset.singleton_nonempty (cell1D 1)
  rule p := p ⟨cell1D 1, Finset.mem_singleton_self (cell1D 1)⟩

/-- The 1D left-shift-and-toggle local rule on `Bool` reading and negating `cell1D 1`. -/
def shiftLeftToggleRule : LocalRule Bool 1 where
  neighborhood := {cell1D 1}
  neighborhood_nonempty := Finset.singleton_nonempty (cell1D 1)
  rule p := !(p ⟨cell1D 1, Finset.mem_singleton_self (cell1D 1)⟩)

private lemma shiftLeftRule_ne_toggle : shiftLeftRule ≠ shiftLeftToggleRule := by
  intro h
  have h1 := congrArg (fun r : LocalRule Bool 1 ↦ r.rule (fun _ ↦ true)) h
  exact Bool.noConfusion h1

/-- The uniform 1D left shift on `Bool` packaged as a `SubsetNUCA Bool 1 Set.univ`. -/
def leftShiftNUCA : SubsetNUCA Bool 1 Set.univ where
  ruleSet := {shiftLeftRule}
  ruleSet_finite := Set.finite_singleton shiftLeftRule
  dist _ := shiftLeftRule
  dist_mem _ := Set.mem_singleton shiftLeftRule
  neighborhood_subset _ _ _ := trivial

/-- `leftShiftNUCA` is a uniform CA. -/
theorem leftShiftNUCA_isUniformCA : leftShiftNUCA.IsUniformCA := by
  rw [SubsetNUCA.isUniformCA_iff]
  exact Set.subsingleton_singleton

/-- `leftShiftNUCA` has a recurrent rule distribution. -/
theorem leftShiftNUCA_isRecurrent : leftShiftNUCA.IsRecurrent :=
  leftShiftNUCA_isUniformCA.isRecurrent

private lemma leftShiftNUCA_fullMap_apply (c : Cell 1 → Bool) (x : Cell 1) :
    leftShiftNUCA.fullMap c x = c (x + cell1D 1) := by
  rw [leftShiftNUCA.fullMap_apply]
  rfl

private lemma leftShiftNUCA_fullMap_iterate (t : ℕ) (c : Cell 1 → Bool) (x : Cell 1) :
    leftShiftNUCA.fullMap^[t] c x = c (x + cell1D (t : ℤ)) := by
  induction t generalizing c x with
  | zero =>
    have h0 : x + cell1D ((0 : ℕ) : ℤ) = x := by
      ext i
      simp
    rw [Function.iterate_zero_apply, h0]
  | succ t ih =>
    rw [Function.iterate_succ_apply', leftShiftNUCA_fullMap_apply, ih, add_assoc, cell1D_add]
    have hcast : (1 + (t : ℤ)) = ((t + 1 : ℕ) : ℤ) := by omega
    rw [hcast]

/-- `leftShiftNUCA.fullMap` is topologically transitive. -/
theorem leftShiftNUCA_isTopologicallyTransitive_fullMap :
    Dynamics.IsTopologicallyTransitive leftShiftNUCA.fullMap := by
  rw [← isTopologicallyTransitive_iff_of_homeomorph leftShiftNUCA.semiconj_fullDomainConfigEquiv,
    isTopologicallyTransitive_iff_cylinder]
  intro c₀ e₀ D E _ _
  let c : Cell 1 → Bool := fullDomainConfigEquiv Bool 1 c₀
  let e : Cell 1 → Bool := fullDomainConfigEquiv Bool 1 e₀
  let R : ℕ := (D ∪ E).sup fun x ↦ (x 0).natAbs
  let t : ℕ := 2 * R + 1
  let g : Cell 1 → Bool := fun z ↦ if R < z 0 then e (z - cell1D (t : ℤ)) else c z
  have hg_D : (fullDomainConfigEquiv Bool 1).symm g ∈ cylinder c₀ (D : Set (Cell 1)) := by
    rw [mem_cylinder_iff]
    intro x hxD
    have hx_le : (x.1 0).natAbs ≤ R :=
      Finset.le_sup (f := fun y : Cell 1 ↦ (y 0).natAbs)
        (Finset.mem_union_left E (Finset.mem_coe.mp hxD))
    have hnot : ¬ (R : ℤ) < x.1 0 := by omega
    simp only [fullDomainConfigEquiv_symm_apply, fullDomainConfigEquiv_apply, c, g,
      ite_eq_right hnot]
  have hg_E : leftShiftNUCA.globalMap^[t] ((fullDomainConfigEquiv Bool 1).symm g) ∈
      cylinder e₀ (E : Set (Cell 1)) := by
    rw [mem_cylinder_iff]
    intro y hyE
    have hy_le : (y.1 0).natAbs ≤ R :=
      Finset.le_sup (f := fun z : Cell 1 ↦ (z 0).natAbs)
        (Finset.mem_union_right D (Finset.mem_coe.mp hyE))
    have hconj := congrArg (fun f : Cell 1 → Bool ↦ f y.1)
      (leftShiftNUCA.semiconj_fullDomainConfigEquiv.iterate_right t
        ((fullDomainConfigEquiv Bool 1).symm g))
    have hy_gt : (R : ℤ) < (y.1 + cell1D (t : ℤ)) 0 := by
      simp only [Pi.add_apply, cell1D_apply, t]
      omega
    have heval : leftShiftNUCA.fullMap^[t] g y.1 = e y.1 := by
      rw [leftShiftNUCA_fullMap_iterate]
      dsimp only [g]
      rw [ite_eq_left hy_gt, add_sub_cancel_right]
    simpa only [fullDomainConfigEquiv_apply, Homeomorph.apply_symm_apply, e] using
      hconj.trans heval
  exact ⟨t, _, ⟨(fullDomainConfigEquiv Bool 1).symm g, hg_D, rfl⟩, hg_E⟩

/-- `leftShiftNUCA.fullMap` is sensitive to initial conditions. -/
theorem leftShiftNUCA_isSensitive_fullMap :
    Dynamics.IsSensitive leftShiftNUCA.fullMap :=
  isSensitive_fullMap_of_isRecurrent_of_isTopologicallyTransitive
    leftShiftNUCA_isRecurrent leftShiftNUCA_isTopologicallyTransitive_fullMap

/-- `leftShiftNUCA.globalMap` is sensitive to initial conditions. -/
theorem leftShiftNUCA_isSensitive_globalMap :
    Dynamics.IsSensitive leftShiftNUCA.globalMap :=
  (isSensitive_globalMap_iff_fullMap leftShiftNUCA).mpr leftShiftNUCA_isSensitive_fullMap

/-- A genuinely non-uniform 2-periodic 1D shift-toggle NUCA on `Bool`: even cells apply
`shiftLeftRule` while odd cells apply `shiftLeftToggleRule`. -/
def altShiftNUCA : SubsetNUCA Bool 1 Set.univ where
  ruleSet := {shiftLeftRule, shiftLeftToggleRule}
  ruleSet_finite := (Set.finite_singleton shiftLeftToggleRule).insert shiftLeftRule
  dist x := if x.1 0 % 2 = 0 then shiftLeftRule else shiftLeftToggleRule
  dist_mem x :=
    if h : x.1 0 % 2 = 0 then
      (ite_eq_left h).symm ▸ Set.mem_insert shiftLeftRule {shiftLeftToggleRule}
    else
      (ite_eq_right h).symm ▸ Set.mem_insert_of_mem shiftLeftRule (Set.mem_singleton _)
  neighborhood_subset _ _ _ := trivial

private lemma altShiftNUCA_dist (x : ↥(Set.univ : Set (Cell 1))) :
    altShiftNUCA.dist x = if x.1 0 % 2 = 0 then shiftLeftRule else shiftLeftToggleRule := rfl

/-- `altShiftNUCA` is strictly non-uniform (`¬ altShiftNUCA.IsUniformCA`). -/
theorem altShiftNUCA_not_isUniformCA : ¬ altShiftNUCA.IsUniformCA := by
  intro hu
  have h0 : altShiftNUCA.dist ⟨cell1D 0, trivial⟩ ∈ altShiftNUCA.ruleSet :=
    altShiftNUCA.dist_mem ⟨cell1D 0, trivial⟩
  have h1 : altShiftNUCA.dist ⟨cell1D 1, trivial⟩ ∈ altShiftNUCA.ruleSet :=
    altShiftNUCA.dist_mem ⟨cell1D 1, trivial⟩
  have heq := (SubsetNUCA.isUniformCA_iff.mp hu) h0 h1
  rw [altShiftNUCA_dist, altShiftNUCA_dist] at heq
  have hd0 : (if (cell1D 0) 0 % 2 = 0 then shiftLeftRule else shiftLeftToggleRule) =
      shiftLeftRule := ite_eq_left (by simp)
  have hd1 : (if (cell1D 1) 0 % 2 = 0 then shiftLeftRule else shiftLeftToggleRule) =
      shiftLeftToggleRule := ite_eq_right (by simp)
  rw [hd0, hd1] at heq
  exact shiftLeftRule_ne_toggle heq

/-- `altShiftNUCA` has a 2-periodic, hence spatially recurrent, rule distribution. -/
theorem altShiftNUCA_isRecurrent : altShiftNUCA.IsRecurrent := by
  rw [SubsetNUCA.isRecurrent_iff, isRecurrentRuleDist_iff]
  intro _
  refine ⟨cell1D 2, ?_, fun y _ ↦ ?_⟩
  · intro h0
    have h00 := congrFun h0 0
    simp at h00
  · rw [altShiftNUCA_dist, altShiftNUCA_dist]
    have hmod : (y + cell1D 2) 0 % 2 = y 0 % 2 := by
      simp only [Pi.add_apply, cell1D_apply]
      omega
    rw [hmod]

private lemma altShiftNUCA_fullMap_apply (c : Cell 1 → Bool) (x : Cell 1) :
    altShiftNUCA.fullMap c x =
      if x 0 % 2 = 0 then c (x + cell1D 1) else !(c (x + cell1D 1)) := by
  rw [altShiftNUCA.fullMap_apply, altShiftNUCA_dist]
  dsimp only
  by_cases h : x 0 % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

private lemma altShiftNUCA_fullMap_sq (c : Cell 1 → Bool) (x : Cell 1) :
    altShiftNUCA.fullMap^[2] c x = !(c (x + cell1D 2)) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, altShiftNUCA_fullMap_apply,
    altShiftNUCA_fullMap_apply]
  have hadd : (x + cell1D 1) + cell1D 1 = x + cell1D 2 := by
    rw [add_assoc, cell1D_add]
    rfl
  rw [hadd]
  by_cases hpar : x 0 % 2 = 0
  · have hpar1 : (x + cell1D 1) 0 % 2 ≠ 0 := by
      simp only [Pi.add_apply, cell1D_apply]
      omega
    rw [ite_eq_left hpar, ite_eq_right hpar1]
  · have hpar1 : (x + cell1D 1) 0 % 2 = 0 := by
      simp only [Pi.add_apply, cell1D_apply]
      omega
    rw [ite_eq_right hpar, ite_eq_left hpar1]

private lemma altShiftNUCA_fullMap_four (c : Cell 1 → Bool) (x : Cell 1) :
    altShiftNUCA.fullMap^[4] c x = c (x + cell1D 4) := by
  have hstep : altShiftNUCA.fullMap^[4] c = altShiftNUCA.fullMap^[2] (altShiftNUCA.fullMap^[2] c) :=
    Function.iterate_add_apply altShiftNUCA.fullMap 2 2 c
  rw [hstep, altShiftNUCA_fullMap_sq, altShiftNUCA_fullMap_sq, Bool.not_not, add_assoc, cell1D_add]
  rfl

private lemma altShiftNUCA_fullMap_four_mul (k : ℕ) (c : Cell 1 → Bool) (x : Cell 1) :
    altShiftNUCA.fullMap^[4 * k] c x = c (x + cell1D ((4 * k : ℕ) : ℤ)) := by
  induction k generalizing c x with
  | zero =>
    have h0 : x + cell1D (((4 * 0 : ℕ) : ℤ)) = x := by
      ext i
      simp
    rw [Nat.mul_zero, Function.iterate_zero_apply, h0]
  | succ k ih =>
    conv_lhs =>
      rw [Nat.mul_succ, Function.iterate_add_apply, ih, altShiftNUCA_fullMap_four, add_assoc,
        cell1D_add]
    have hcast : ((4 * k : ℕ) : ℤ) + 4 = ((4 * (k + 1) : ℕ) : ℤ) := by omega
    rw [hcast]

/-- `altShiftNUCA.fullMap` is topologically transitive. -/
theorem altShiftNUCA_isTopologicallyTransitive_fullMap :
    Dynamics.IsTopologicallyTransitive altShiftNUCA.fullMap := by
  rw [← isTopologicallyTransitive_iff_of_homeomorph altShiftNUCA.semiconj_fullDomainConfigEquiv,
    isTopologicallyTransitive_iff_cylinder]
  intro c₀ e₀ D E _ _
  let c : Cell 1 → Bool := fullDomainConfigEquiv Bool 1 c₀
  let e : Cell 1 → Bool := fullDomainConfigEquiv Bool 1 e₀
  let R : ℕ := (D ∪ E).sup fun x ↦ (x 0).natAbs
  let t : ℕ := 4 * (R + 1)
  let g : Cell 1 → Bool := fun z ↦ if R < z 0 then e (z - cell1D (t : ℤ)) else c z
  have hg_D : (fullDomainConfigEquiv Bool 1).symm g ∈ cylinder c₀ (D : Set (Cell 1)) := by
    rw [mem_cylinder_iff]
    intro x hxD
    have hx_le : (x.1 0).natAbs ≤ R :=
      Finset.le_sup (f := fun y : Cell 1 ↦ (y 0).natAbs)
        (Finset.mem_union_left E (Finset.mem_coe.mp hxD))
    have hnot : ¬ (R : ℤ) < x.1 0 := by omega
    simp only [fullDomainConfigEquiv_symm_apply, fullDomainConfigEquiv_apply, c, g,
      ite_eq_right hnot]
  have hg_E : altShiftNUCA.globalMap^[t] ((fullDomainConfigEquiv Bool 1).symm g) ∈
      cylinder e₀ (E : Set (Cell 1)) := by
    rw [mem_cylinder_iff]
    intro y hyE
    have hy_le : (y.1 0).natAbs ≤ R :=
      Finset.le_sup (f := fun z : Cell 1 ↦ (z 0).natAbs)
        (Finset.mem_union_right D (Finset.mem_coe.mp hyE))
    have hconj := congrArg (fun f : Cell 1 → Bool ↦ f y.1)
      (altShiftNUCA.semiconj_fullDomainConfigEquiv.iterate_right t
        ((fullDomainConfigEquiv Bool 1).symm g))
    have hy_gt : (R : ℤ) < (y.1 + cell1D (t : ℤ)) 0 := by
      simp only [Pi.add_apply, cell1D_apply, t]
      omega
    have heval : altShiftNUCA.fullMap^[t] g y.1 = e y.1 := by
      rw [altShiftNUCA_fullMap_four_mul (R + 1)]
      dsimp only [g]
      rw [ite_eq_left hy_gt, add_sub_cancel_right]
    simpa only [fullDomainConfigEquiv_apply, Homeomorph.apply_symm_apply, e] using
      hconj.trans heval
  exact ⟨t, _, ⟨(fullDomainConfigEquiv Bool 1).symm g, hg_D, rfl⟩, hg_E⟩

/-- `altShiftNUCA.fullMap` is sensitive to initial conditions. -/
theorem altShiftNUCA_isSensitive_fullMap :
    Dynamics.IsSensitive altShiftNUCA.fullMap :=
  isSensitive_fullMap_of_isRecurrent_of_isTopologicallyTransitive
    altShiftNUCA_isRecurrent altShiftNUCA_isTopologicallyTransitive_fullMap

/-- Joint non-vacuity witness for the Section 5 theorem: there exists a genuinely non-uniform
1D NUCA on `Bool` that is spatially recurrent and topologically transitive, and hence sensitive for
both `fullMap` and `globalMap`. -/
theorem recurrent_sensitivity_nonvacuity :
    ∃ A : SubsetNUCA Bool 1 Set.univ,
      ¬ A.IsUniformCA ∧
        A.IsRecurrent ∧
        Dynamics.IsTopologicallyTransitive A.fullMap ∧
        Dynamics.IsSensitive A.fullMap ∧
        Dynamics.IsSensitive A.globalMap :=
  ⟨altShiftNUCA,
    altShiftNUCA_not_isUniformCA,
    altShiftNUCA_isRecurrent,
    altShiftNUCA_isTopologicallyTransitive_fullMap,
    altShiftNUCA_isSensitive_fullMap,
    (isSensitive_globalMap_iff_fullMap altShiftNUCA).mpr altShiftNUCA_isSensitive_fullMap⟩

end NonvacuityWitnesses

end Papers.arxiv_2605_22762
