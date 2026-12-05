module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Bretto, Alain Faisant, Neda Moradi,
   Mehrdad Nasernejad, "Linear representation of groups associated to graphs", arXiv:2607.15287,
   https://arxiv.org/abs/2607.15287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15287.Defs
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace

/-!
# Canonical decomposition of the graph module $\mathbb{V}(\Gamma)$

Formalizes Section 5 of *Linear representation of groups associated to graphs* (`arXiv:2607.15287`):
the principal-ideal simple $R$-modules $(\xi_u)$ (Lemma 5.1), the vertex-to-ideal isomorphisms
(Proposition 5.2), the vertex/edge partition into isolated vertices, isolated edges, and
non-isolated vertices, the canonical decomposition into pairwise non-isomorphic simple ideals
(Theorem 5.3), the vertex-count identity, and the `m`-graph multiplicity decompositions.

## Source correspondence

- Section 5, Lemma 5.1, Proposition 5.2, Theorem 5.3, and the vertex-count identity
  (`18-6-2026-linearRepresentationJA.tex`: L434–539).
-/

public section

namespace Papers.arxiv_2607_15287

open scoped MonoidAlgebra Graph

/-! ### Principal ideal simple $R$-modules $(\xi_u)$ -/

section XiIdeal

variable {E : Type*} [Finite E]

/-- The group-algebra element $\xi_u = \sum_{a \in \mathbb{E}} \chi_u(a) a \in R$ associated to
`u : EdgeGroup E`. -/
noncomputable def xi (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) : GroupAlgebra p E :=
  let : Finite (EdgeGroup E) := finite_edgeGroup E
  let : Fintype (EdgeGroup E) := Fintype.ofFinite (EdgeGroup E)
  ∑ a : EdgeGroup E, MonoidAlgebra.single a (evalChar p (dualChar u) a)

lemma xi_def (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) :
    xi p u = ∑ᶠ a : EdgeGroup E, MonoidAlgebra.single a (evalChar p (dualChar u) a) := by
  let : Finite (EdgeGroup E) := finite_edgeGroup E
  let : Fintype (EdgeGroup E) := Fintype.ofFinite (EdgeGroup E)
  rw [xi, finsum_eq_sum_of_fintype]

@[simp]
lemma xi_apply (p : ℕ) [Fact p.Prime] (u a : EdgeGroup E) :
    (xi p u).coeff a = evalChar p (dualChar u) a := by
  classical
  have : Finite (EdgeGroup E) := finite_edgeGroup E
  have : Fintype (EdgeGroup E) := Fintype.ofFinite (EdgeGroup E)
  rw [xi_def, finsum_eq_sum_of_fintype, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp [Finsupp.single_apply]

lemma xi_ne_zero (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) : xi p u ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun r : GroupAlgebra p E ↦ r.coeff 1) h; simp at h1

/-- The principal ideal $(\xi_u) = \xi_u R$ of $R = \overline{\mathbb{F}}_p[\mathbb{E}]$. -/
noncomputable def xiIdeal (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) : Ideal (GroupAlgebra p E) :=
  Ideal.span {xi p u}

lemma xiIdeal_def (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) :
    xiIdeal p u = Ideal.span {xi p u} := by rfl

lemma xi_mem_xiIdeal (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) : xi p u ∈ xiIdeal p u := by
  rw [xiIdeal_def]; exact Ideal.subset_span (Set.mem_singleton _)

/-- Right-multiplication of $\xi_u$ by a group element $b \in \mathbb{E}$ scales by $\chi_u(b)$. -/
theorem xi_mul_single (p : ℕ) [Fact p.Prime] (u b : EdgeGroup E) :
    xi p u * MonoidAlgebra.single b (1 : AlgBar p) = evalChar p (dualChar u) b • xi p u := by
  have : Finite (EdgeGroup E) := finite_edgeGroup E
  have : Fintype (EdgeGroup E) := Fintype.ofFinite (EdgeGroup E)
  rw [xi_def, finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.smul_sum]
  calc
    ∑ a : EdgeGroup E,
        MonoidAlgebra.single a (evalChar p (dualChar u) a) * MonoidAlgebra.single b 1
      = ∑ a : EdgeGroup E, MonoidAlgebra.single (a * b) (evalChar p (dualChar u) a) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [MonoidAlgebra.single_mul_single, mul_one]
    _ = ∑ c : EdgeGroup E,
          MonoidAlgebra.single (c * b * b) (evalChar p (dualChar u) (c * b)) :=
          (Equiv.sum_comp (Equiv.mulRight b)
            (fun a ↦ MonoidAlgebra.single (a * b) (evalChar p (dualChar u) a))).symm
    _ = _ := Finset.sum_congr rfl fun c _ ↦ by
          rw [mul_assoc, edgeGroup_mul_self, mul_one, evalChar_mul, mul_comm,
            MonoidAlgebra.smul_single']

/-- Left-multiplication of $\xi_u$ by a group element $b \in \mathbb{E}$ scales by $\chi_u(b)$. -/
theorem single_mul_xi (p : ℕ) [Fact p.Prime] (u b : EdgeGroup E) :
    MonoidAlgebra.single b (1 : AlgBar p) * xi p u = evalChar p (dualChar u) b • xi p u := by
  rw [mul_comm, xi_mul_single]

private lemma groupAlgebra_eq_finsum_single (p : ℕ) [Fact p.Prime] (r : GroupAlgebra p E) :
    r = ∑ᶠ b : EdgeGroup E, r.coeff b • MonoidAlgebra.single b (1 : AlgBar p) := by
  classical
  have : Finite (EdgeGroup E) := finite_edgeGroup E
  have : Fintype (EdgeGroup E) := Fintype.ofFinite (EdgeGroup E)
  rw [finsum_eq_sum_of_fintype]; apply MonoidAlgebra.ext; ext a
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']; simp [Finsupp.single_apply]

/-- Action of a general element $r \in R$ on $\xi_u$. -/
theorem ring_mul_xi (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) (r : GroupAlgebra p E) :
    r * xi p u = (∑ᶠ b : EdgeGroup E, r.coeff b * evalChar p (dualChar u) b) • xi p u := by
  have : Finite (EdgeGroup E) := finite_edgeGroup E
  have : Fintype (EdgeGroup E) := Fintype.ofFinite (EdgeGroup E)
  conv_lhs => rw [groupAlgebra_eq_finsum_single p r]
  rw [finsum_eq_sum_of_fintype, Finset.sum_mul, finsum_eq_sum_of_fintype, Finset.sum_smul]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_mul_assoc, single_mul_xi, smul_smul]

/-- Right-multiplication form of `ring_mul_xi`. -/
theorem xi_mul_ring (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) (r : GroupAlgebra p E) :
    xi p u * r = (∑ᶠ b : EdgeGroup E, r.coeff b * evalChar p (dualChar u) b) • xi p u := by
  rw [mul_comm, ring_mul_xi]

/-- Membership characterization of $(\xi_u)$: $x \in (\xi_u)$ iff $x = c \cdot \xi_u$. -/
theorem mem_xiIdeal_iff (p : ℕ) [Fact p.Prime] {u : EdgeGroup E} {x : GroupAlgebra p E} :
    x ∈ xiIdeal p u ↔ ∃ c : AlgBar p, x = c • xi p u := by
  rw [xiIdeal_def, Ideal.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨_, hr.trans (xi_mul_ring p u r)⟩,
    fun ⟨c, hc⟩ ↦ ⟨algebraMap (AlgBar p) (GroupAlgebra p E) c, by
      rw [hc, mul_comm, ← Algebra.smul_def]⟩⟩

/-- The principal ideal $(\xi_u)$ coincides as a set with $\overline{\mathbb{F}}_p \xi_u$. -/
theorem xiIdeal_eq_span_algBar (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) :
    (xiIdeal p u : Set (GroupAlgebra p E)) =
      (Submodule.span (AlgBar p) {xi p u} : Set (GroupAlgebra p E)) := by
  ext x; simp only [SetLike.mem_coe, mem_xiIdeal_iff, Submodule.mem_span_singleton, eq_comm]

private noncomputable def algBarEquivXiIdeal (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) :
    AlgBar p ≃ₗ[AlgBar p] xiIdeal p u :=
  LinearEquiv.ofBijective
    { toFun := fun c ↦ ⟨c • xi p u, (mem_xiIdeal_iff p).mpr ⟨c, rfl⟩⟩
      map_add' := fun c d ↦ Subtype.ext (add_smul c d (xi p u))
      map_smul' := fun c d ↦ Subtype.ext (mul_smul c d (xi p u)) }
    ⟨fun c d h ↦ sub_eq_zero.mp ((smul_eq_zero.mp (by
        have hcd : c • xi p u = d • xi p u := congrArg Subtype.val h
        rw [sub_smul, hcd, sub_self])).resolve_right (xi_ne_zero p u)),
      fun ⟨_, hx⟩ ↦ by rcases (mem_xiIdeal_iff p).mp hx with ⟨c, rfl⟩; exact ⟨c, rfl⟩⟩

/-- The principal ideal $(\xi_u)$ is 1-dimensional over $\overline{\mathbb{F}}_p$. -/
theorem finrank_xiIdeal (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) :
    Module.finrank (AlgBar p) (xiIdeal p u) = 1 := by
  rw [← (algBarEquivXiIdeal p u).finrank_eq, Module.finrank_self]

/-- The principal ideal $(\xi_u)$ is a simple $R$-module. -/
theorem isSimpleModule_xiIdeal (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) :
    IsSimpleModule (GroupAlgebra p E) (xiIdeal p u) := by
  have : Nontrivial (xiIdeal p u) :=
    ⟨⟨⟨xi p u, xi_mem_xiIdeal p u⟩, 0, fun h ↦ xi_ne_zero p u (congrArg Subtype.val h)⟩⟩
  refine { eq_bot_or_eq_top := fun N ↦
    (em (N = ⊥)).imp_right fun hbot ↦ eq_top_iff.mpr fun y _ ↦ ?_ }
  have hex : ∃ z ∈ N, z ≠ (0 : xiIdeal p u) := by
    by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr h)
  rcases hex with ⟨z, hzN, hz0⟩; rcases (mem_xiIdeal_iff p).mp z.2 with ⟨c, hc⟩
  have hc0 : c ≠ 0 := fun hc0 ↦ hz0 (Subtype.ext (by simp [hc, hc0]))
  rcases (mem_xiIdeal_iff p).mp y.2 with ⟨d, hd⟩
  have hy : y = algebraMap (AlgBar p) (GroupAlgebra p E) (d * c⁻¹) • z := Subtype.ext <| by
    change y.1 = algebraMap (AlgBar p) (GroupAlgebra p E) (d * c⁻¹) * z.1
    rw [← Algebra.smul_def, hc, hd, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  exact hy ▸ N.smul_mem _ hzN

/-- The $\overline{\mathbb{F}}_p$-representation of $\mathbb{E}$ associated to $(\xi_u)$. -/
noncomputable def xiRep (p : ℕ) [Fact p.Prime] (u : EdgeGroup E) :
    Representation (AlgBar p) (EdgeGroup E) (xiIdeal p u) :=
  Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E) (xiIdeal p u)

/-- Action of $a \in \mathbb{E}$ on $(\xi_u)$ scales by $\chi_u(a)$. -/
@[simp]
lemma xiRep_apply (p : ℕ) [Fact p.Prime] (u a : EdgeGroup E) (v : xiIdeal p u) :
    xiRep p u a v = evalChar p (dualChar u) a • v := by
  rcases (mem_xiIdeal_iff p).mp v.2 with ⟨c, hc⟩
  apply Subtype.ext
  change MonoidAlgebra.of (AlgBar p) (EdgeGroup E) a * v.1 = evalChar p (dualChar u) a • v.1
  rw [MonoidAlgebra.of_apply, hc, mul_smul_comm, single_mul_xi, smul_comm]

/-- The character of the representation associated to $(\xi_u)$ is $\chi_u$. -/
theorem character_xiRep (p : ℕ) [Fact p.Prime] (u a : EdgeGroup E) :
    (xiRep p u).character a = evalChar p (dualChar u) a := by
  have : Module.Finite (AlgBar p) (xiIdeal p u) := Module.Finite.equiv (algBarEquivXiIdeal p u)
  have hmap : xiRep p u a = evalChar p (dualChar u) a • LinearMap.id := by ext v; simp
  rw [Representation.character, hmap, map_smul, LinearMap.trace_id, finrank_xiIdeal]; simp

/-- For an odd prime $p$, the simple $R$-modules $(\xi_u)$ and $(\xi_v)$ are isomorphic iff
$u = v$. -/
theorem xiIdeal_linearEquiv_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (u v : EdgeGroup E) :
    Nonempty (xiIdeal p u ≃ₗ[GroupAlgebra p E] xiIdeal p v) ↔ u = v := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨LinearEquiv.refl _ _⟩⟩
  let g : xiIdeal p u := ⟨xi p u, xi_mem_xiIdeal p u⟩
  have heg0 : (e g).1 ≠ 0 := fun h ↦
    xi_ne_zero p u (congrArg Subtype.val (e.injective ((Subtype.ext h).trans (map_zero e).symm)))
  refine dualChar_injective (evalChar_injective hp (funext fun a ↦ ?_))
  have hact : ∀ (w : EdgeGroup E) (z : xiIdeal p w),
      MonoidAlgebra.single a (1 : AlgBar p) • z =
        algebraMap (AlgBar p) (GroupAlgebra p E) (evalChar p (dualChar w) a) • z := fun w z ↦ by
    rw [algebraMap_smul]; change xiRep p w a z = _; exact xiRep_apply p w a z
  have hmap := congrArg (fun z : xiIdeal p v ↦ z.1) (congrArg e (hact u g))
  rw [map_smul, map_smul, hact v (e g)] at hmap
  have heq : evalChar p (dualChar u) a • (e g).1 = evalChar p (dualChar v) a • (e g).1 := by
    simpa [Algebra.smul_def] using hmap.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, heq, sub_self])).resolve_right heg0)

end XiIdeal

/-! ### Generic diagonal-representation and `DirectSum` helpers -/

section Helpers

section Diag

variable {p : ℕ} [Fact p.Prime] {E V : Type*}
  (ρ : Representation (AlgBar p) (EdgeGroup E) (V →₀ AlgBar p)) (γ : V → EdgeGroup E)
  (hρ : ∀ a x, ρ a (Finsupp.single x (1 : AlgBar p)) =
    evalChar p (dualChar (γ x)) a • Finsupp.single x (1 : AlgBar p))
include hρ

private lemma diag_single_smul (a : EdgeGroup E) (x : V) :
    MonoidAlgebra.single a (1 : AlgBar p) • ρ.asModuleEquiv.symm (Finsupp.single x 1) =
      evalChar p (dualChar (γ x)) a • ρ.asModuleEquiv.symm (Finsupp.single x 1) := by
  rw [← MonoidAlgebra.of_apply, ← Representation.asModuleEquiv_symm_map_rho, hρ, map_smul]

variable [Finite E]

private lemma diag_ring_smul (r : GroupAlgebra p E) (x : V) :
    r • ρ.asModuleEquiv.symm (Finsupp.single x 1) =
      (∑ᶠ a : EdgeGroup E, r.coeff a * evalChar p (dualChar (γ x)) a) •
        ρ.asModuleEquiv.symm (Finsupp.single x 1) := by
  have : Finite (EdgeGroup E) := finite_edgeGroup E
  have : Fintype (EdgeGroup E) := Fintype.ofFinite (EdgeGroup E)
  conv_lhs => rw [groupAlgebra_eq_finsum_single p r]
  rw [finsum_eq_sum_of_fintype, Finset.sum_smul, finsum_eq_sum_of_fintype, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_assoc, diag_single_smul ρ γ hρ, smul_smul]

private lemma diag_mem_span_iff {x : V} {v : ρ.asModule} :
    v ∈ Submodule.span (GroupAlgebra p E) {ρ.asModuleEquiv.symm (Finsupp.single x 1)} ↔
      ∃ c : AlgBar p, v = c • ρ.asModuleEquiv.symm (Finsupp.single x 1) := by
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨_, hr ▸ diag_ring_smul ρ γ hρ r x⟩,
    fun ⟨c, hc⟩ ↦ ⟨algebraMap (AlgBar p) (GroupAlgebra p E) c, hc ▸ algebraMap_smul _ _ _⟩⟩

private noncomputable def diagSubmoduleEquivXiIdeal (x : V) :
    Submodule.span (GroupAlgebra p E)
      {ρ.asModuleEquiv.symm (Finsupp.single x 1)} ≃ₗ[GroupAlgebra p E]
      xiIdeal p (γ x) := by
  let gen : ρ.asModule := ρ.asModuleEquiv.symm (Finsupp.single x 1)
  have hcv : ∀ v : Submodule.span (GroupAlgebra p E) {gen}, v.1 = (ρ.asModuleEquiv v.1 x) • gen :=
    fun v ↦ by
      rcases (diag_mem_span_iff ρ γ hρ).mp v.2 with ⟨c, hc⟩
      have h : ρ.asModuleEquiv v.1 x = c := by rw [hc, map_smul, LinearEquiv.apply_symm_apply]; simp
      rw [h, hc]
  have hcw : ∀ w : xiIdeal p (γ x), w.1 = (w.1.coeff 1) • xi p (γ x) := fun w ↦ by
    rcases (mem_xiIdeal_iff p).mp w.2 with ⟨c, hc⟩; rw [show w.1.coeff 1 = c by rw [hc]; simp, hc]
  exact
    { toFun := fun v ↦ ⟨(ρ.asModuleEquiv v.1 x) • xi p (γ x), (mem_xiIdeal_iff p).mpr ⟨_, rfl⟩⟩
      invFun := fun w ↦ ⟨(w.1.coeff 1) • gen, (diag_mem_span_iff ρ γ hρ).mpr ⟨_, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul])
      map_smul' := fun r v ↦ Subtype.ext <| by
        set c := ρ.asModuleEquiv v.1 x
        have hrv : r • v.1 =
            (c * ∑ᶠ a : EdgeGroup E, r.coeff a * evalChar p (dualChar (γ x)) a) • gen := by
          rw [hcv v, smul_comm, diag_ring_smul ρ γ hρ, smul_smul]
        change (ρ.asModuleEquiv (r • v.1) x) • xi p (γ x) = r * (c • xi p (γ x))
        rw [hrv, map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, mul_smul_comm, ring_mul_xi, smul_smul]
      left_inv := fun v ↦ Subtype.ext <| by
        change (((ρ.asModuleEquiv v.1 x • xi p (γ x)).coeff 1)) • gen = v.1
        simpa using (hcv v).symm
      right_inv := fun w ↦ Subtype.ext <| by
        change (ρ.asModuleEquiv ((w.1.coeff 1) • gen) x) • xi p (γ x) = w.1
        rw [map_smul, LinearEquiv.apply_symm_apply]; simpa using (hcw w).symm }

private noncomputable def diagAsModuleEquivDirectSum :
    ρ.asModule ≃ₗ[GroupAlgebra p E] (DirectSum V fun x ↦ xiIdeal p (γ x)) := by
  classical
  let R := GroupAlgebra p E
  let invLin : (DirectSum V fun x ↦ xiIdeal p (γ x)) →ₗ[R] ρ.asModule :=
    DirectSum.toModule R V ρ.asModule
      (fun x ↦ (Submodule.span R {ρ.asModuleEquiv.symm (Finsupp.single x 1)}).subtype.comp
        (diagSubmoduleEquivXiIdeal ρ γ hρ x).symm.toLinearMap)
  have hof : ∀ (y : V) (z : xiIdeal p (γ y)),
      invLin (DirectSum.lof R V (fun x ↦ xiIdeal p (γ x)) y z) =
        (z.1.coeff 1) • ρ.asModuleEquiv.symm (Finsupp.single y 1) := fun y z ↦ by
    simp [invLin, diagSubmoduleEquivXiIdeal]
  refine (LinearEquiv.ofBijective invLin ⟨(injective_iff_map_eq_zero _).mpr fun d hd ↦ ?_,
    fun v ↦ ?_⟩).symm
  · have heval : ∀ (x : V) (e : DirectSum V fun y ↦ xiIdeal p (γ y)),
        ρ.asModuleEquiv (invLin e) x = (e x : GroupAlgebra p E).coeff 1 := fun x e ↦ by
      induction e using DirectSum.induction_on with
      | zero => simp
      | of y z =>
        change ρ.asModuleEquiv (invLin (DirectSum.lof R V _ y z)) x = _
        rw [hof, map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, Finsupp.single_apply,
          smul_eq_mul, DirectSum.of_apply]
        split_ifs with hyx
        · subst hyx; simp
        · simp
      | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    ext x
    have h0 := congrArg (fun v : ρ.asModule ↦ ρ.asModuleEquiv v x) hd
    rw [heval, map_zero] at h0
    rcases (mem_xiIdeal_iff p).mp (d x).2 with ⟨c, hc⟩
    simp [hc, show c = 0 by rw [hc] at h0; simpa using h0]
  · set w : V →₀ AlgBar p := ρ.asModuleEquiv v
    refine ⟨∑ x ∈ w.support, DirectSum.lof R V (fun y ↦ xiIdeal p (γ y)) x
      ⟨w x • xi p (γ x), (mem_xiIdeal_iff p).mpr ⟨w x, rfl⟩⟩, ρ.asModuleEquiv.injective ?_⟩
    rw [map_sum, map_sum]; ext y; rw [Finset.sum_apply']
    have hterm : ∀ x ∈ w.support,
        ρ.asModuleEquiv (invLin (DirectSum.lof R V (fun z ↦ xiIdeal p (γ z)) x
          ⟨w x • xi p (γ x), (mem_xiIdeal_iff p).mpr ⟨w x, rfl⟩⟩)) y =
          if x = y then w x else 0 := fun x _ ↦ by
      rw [hof, map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, Finsupp.single_apply]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hy : y ∈ w.support
    · simp [hy, w]
    · simp [hy, Finsupp.notMem_support_iff.mp hy, w]

end Diag

private noncomputable def directSumXiCongr (p : ℕ) [Fact p.Prime] {E ι κ : Type*} [Finite E]
    (e : ι ≃ κ) (f : ι → EdgeGroup E) (g : κ → EdgeGroup E) (h : ∀ i, f i = g (e i)) :
    (DirectSum ι fun i ↦ xiIdeal p (f i)) ≃ₗ[GroupAlgebra p E]
      (DirectSum κ fun k ↦ xiIdeal p (g k)) := by
  classical
  exact (DirectSum.lequivCongrLeft (GroupAlgebra p E) e).trans
    (DirectSum.congrLinearEquiv fun k ↦
      LinearEquiv.ofEq _ _ (congrArg (xiIdeal p) (by rw [h (e.symm k), e.apply_symm_apply])))

private noncomputable def directSumSumEquiv (R : Type*) [Semiring R] {ι₁ ι₂ : Type*}
    (M : ι₁ ⊕ ι₂ → Type*) [∀ s, AddCommMonoid (M s)] [∀ s, Module R (M s)] :
    (DirectSum (ι₁ ⊕ ι₂) M) ≃ₗ[R]
      (DirectSum ι₁ fun i ↦ M (Sum.inl i)) × (DirectSum ι₂ fun j ↦ M (Sum.inr j)) := by
  classical
  let A := DirectSum ι₁ fun i ↦ M (Sum.inl i)
  let B := DirectSum ι₂ fun j ↦ M (Sum.inr j)
  let toLin : DirectSum (ι₁ ⊕ ι₂) M →ₗ[R] A × B :=
    DirectSum.toModule R (ι₁ ⊕ ι₂) (A × B) fun s ↦ match s with
      | Sum.inl i => (LinearMap.inl R A B).comp (DirectSum.lof R ι₁ (fun k ↦ M (Sum.inl k)) i)
      | Sum.inr j => (LinearMap.inr R A B).comp (DirectSum.lof R ι₂ (fun k ↦ M (Sum.inr k)) j)
  let invLin : A × B →ₗ[R] DirectSum (ι₁ ⊕ ι₂) M :=
    LinearMap.coprod
      (DirectSum.toModule R ι₁ _ fun i ↦ DirectSum.lof R (ι₁ ⊕ ι₂) M (Sum.inl i))
      (DirectSum.toModule R ι₂ _ fun j ↦ DirectSum.lof R (ι₁ ⊕ ι₂) M (Sum.inr j))
  refine LinearEquiv.ofLinearMap toLin invLin ?_ ?_
  · rw [LinearMap.comp_coprod, ← LinearMap.coprod_inl_inr]
    congr 1 <;> (apply DirectSum.linearMap_ext; intro i; apply LinearMap.ext; intro x; simp [toLin])
  · apply DirectSum.linearMap_ext
    rintro (i | j) <;> apply LinearMap.ext <;> intro x
    · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_comp, toLin, invLin,
        DirectSum.toModule_lof, LinearMap.coprod_apply, LinearMap.inl_apply, map_zero, add_zero]
      exact DirectSum.toModule_lof R _ _
    · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_comp, toLin, invLin,
        DirectSum.toModule_lof, LinearMap.coprod_apply, LinearMap.inr_apply, map_zero, zero_add]
      exact DirectSum.toModule_lof R _ _

private noncomputable def directSumProdBoolEquiv (R : Type*) [Semiring R] {ι : Type*}
    (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (DirectSum (ι × Bool) fun q ↦ M q.1) ≃ₗ[R] (DirectSum ι fun i ↦ M i × M i) := by
  classical
  exact (DirectSum.lequivCongrLeft R (Equiv.sigmaEquivProd ι Bool).symm).trans <|
    (DirectSum.sigmaLcurryEquiv R (δ := fun i (_ : Bool) ↦ M i)).trans <|
    DirectSum.congrLinearEquiv fun i ↦
      (DirectSum.linearEquivFunOnFintype R Bool (fun _ ↦ M i)).trans
        { toFun := fun f ↦ (f false, f true), invFun := fun p b ↦ if b then p.2 else p.1
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun f ↦ by ext b; cases b <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }

end Helpers

/-! ### Vertex subrepresentations -/

section VertexSubmodule

variable (p : ℕ) [Fact p.Prime] {α β : Type*} (G : Graph α β) [Finite E(G)]

/-- The canonical vertex generator $x \in \mathbb{V}(\Gamma)$ viewed in `GraphModule p G`. -/
noncomputable def vertexGen (x : V(G)) : GraphModule p G :=
  (graphRep p G).asModuleEquiv.symm (vertexBasis p G x)

lemma vertexGen_def (x : V(G)) :
    vertexGen p G x = (graphRep p G).asModuleEquiv.symm (vertexBasis p G x) := by rfl

lemma vertexGen_ne_zero (x : V(G)) : vertexGen p G x ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun v : GraphModule p G ↦ ((graphRep p G).asModuleEquiv v) x) h
  simp [vertexGen_def, vertexBasis_def] at h1

/-- The 1-dimensional $R$-submodule $\overline{\mathbb{F}}_p x \subseteq \mathbb{V}(\Gamma)$
associated to a vertex $x \in V(\Gamma)$. -/
noncomputable def vertexSubmodule (x : V(G)) :
    Submodule (GroupAlgebra p E(G)) (GraphModule p G) :=
  Submodule.span (GroupAlgebra p E(G)) {vertexGen p G x}

/-- The additive commutative group structure on `vertexSubmodule p G x` inherited from
$\overline{\mathbb{F}}_p$. -/
noncomputable scoped instance instAddCommGroupVertexSubmodule (x : V(G)) :
    AddCommGroup (vertexSubmodule p G x) :=
  Module.addCommMonoidToAddCommGroup (AlgBar p)

lemma vertexSubmodule_def (x : V(G)) :
    vertexSubmodule p G x = Submodule.span (GroupAlgebra p E(G)) {vertexGen p G x} := by rfl

lemma mem_vertexSubmodule_iff {x : V(G)} {v : GraphModule p G} :
    v ∈ vertexSubmodule p G x ↔ ∃ c : AlgBar p, v = c • vertexGen p G x := by
  rw [vertexSubmodule_def, vertexGen_def, vertexBasis_def]
  exact diag_mem_span_iff (graphRep p G) (gamma G) (fun a y ↦ graphRep_apply_single p G a y 1)

/-- For every vertex $x \in V(\Gamma)$, the $R$-module $\overline{\mathbb{F}}_p x$ is explicitly
isomorphic to the principal ideal $(\xi_{\gamma(x)})$ via
$\lambda x \mapsto \lambda \xi_{\gamma(x)}$. -/
noncomputable def vertexSubmoduleEquivXiIdeal (x : V(G)) :
    vertexSubmodule p G x ≃ₗ[GroupAlgebra p E(G)] xiIdeal p (gamma G x) :=
  (LinearEquiv.ofEq _ _ (by rw [vertexSubmodule_def, vertexGen_def, vertexBasis_def])).trans
    (diagSubmoduleEquivXiIdeal (graphRep p G) (gamma G)
      (fun a y ↦ graphRep_apply_single p G a y 1) x)

@[simp]
lemma vertexSubmoduleEquivXiIdeal_apply_smul (x : V(G)) (c : AlgBar p) :
    (vertexSubmoduleEquivXiIdeal p G x
      ⟨c • vertexGen p G x, (mem_vertexSubmodule_iff p G).mpr ⟨c, rfl⟩⟩ :
        GroupAlgebra p E(G)) = c • xi p (gamma G x) := by
  change ((graphRep p G).asModuleEquiv (c • vertexGen p G x) x) • xi p (gamma G x) = _
  rw [map_smul, vertexGen_def, LinearEquiv.apply_symm_apply]; simp [vertexBasis_def]

@[simp]
lemma vertexSubmoduleEquivXiIdeal_symm_apply_smul (x : V(G)) (c : AlgBar p) :
    ((vertexSubmoduleEquivXiIdeal p G x).symm
      ⟨c • xi p (gamma G x), (mem_xiIdeal_iff p).mpr ⟨c, rfl⟩⟩ :
        GraphModule p G) = c • vertexGen p G x := by
  change ((c • xi p (gamma G x)).coeff 1) •
    (graphRep p G).asModuleEquiv.symm (Finsupp.single x 1) = _
  rw [vertexGen_def, vertexBasis_def]; simp

/-- Each vertex submodule $\overline{\mathbb{F}}_p x$ is a simple $R$-module. -/
theorem isSimpleModule_vertexSubmodule (x : V(G)) :
    IsSimpleModule (GroupAlgebra p E(G)) (vertexSubmodule p G x) :=
  (LinearEquiv.isSimpleModule_iff (vertexSubmoduleEquivXiIdeal p G x)).mpr
    (isSimpleModule_xiIdeal p (gamma G x))

/-- The $\overline{\mathbb{F}}_p$-representation associated to $\overline{\mathbb{F}}_p x$. -/
noncomputable def vertexSubrep (x : V(G)) :
    Representation (AlgBar p) (EdgeGroup E(G)) (vertexSubmodule p G x) :=
  Representation.ofModule' (k := AlgBar p) (G := EdgeGroup E(G)) (vertexSubmodule p G x)

/-- The character of the vertex subrepresentation $\overline{\mathbb{F}}_p x$ is
$\chi_{\gamma(x)}$. -/
theorem character_vertexSubrep (x : V(G)) (a : EdgeGroup E(G)) :
    (vertexSubrep p G x).character a = evalChar p (dualChar (gamma G x)) a := by
  let eAlg := (vertexSubmoduleEquivXiIdeal p G x).symm.restrictScalars (AlgBar p)
  have : Module.Finite (AlgBar p) (xiIdeal p (gamma G x)) :=
    Module.Finite.equiv (algBarEquivXiIdeal p (gamma G x))
  have : Module.Finite (AlgBar p) (vertexSubmodule p G x) := Module.Finite.equiv eAlg
  have hmap : vertexSubrep p G x a = evalChar p (dualChar (gamma G x)) a • LinearMap.id := by
    ext ⟨_, hv⟩
    rcases (mem_vertexSubmodule_iff p G).mp hv with ⟨c, rfl⟩
    change MonoidAlgebra.of (AlgBar p) (EdgeGroup E(G)) a • (c • vertexGen p G x) =
      evalChar p (dualChar (gamma G x)) a • (c • vertexGen p G x)
    rw [MonoidAlgebra.of_apply, smul_comm, vertexGen_def, vertexBasis_def,
      diag_single_smul (graphRep p G) (gamma G) (fun b y ↦ graphRep_apply_single p G b y 1),
      smul_comm]
  rw [Representation.character, hmap, map_smul, LinearMap.trace_id, ← eAlg.finrank_eq,
    finrank_xiIdeal]; simp

/-- Direct-sum decomposition of $\mathbb{V}(\Gamma)$ into vertex principal ideals:
$\mathbb{V}(\Gamma) \simeq \bigoplus_{x \in V(\Gamma)} (\xi_{\gamma(x)})$. -/
noncomputable def graphModuleEquivDirectSum :
    GraphModule p G ≃ₗ[GroupAlgebra p E(G)] (DirectSum V(G) fun x ↦ xiIdeal p (gamma G x)) :=
  diagAsModuleEquivDirectSum (graphRep p G) (gamma G) (fun a y ↦ graphRep_apply_single p G a y 1)

end VertexSubmodule

/-! ### Vertex and edge partition for canonical decomposition -/

section Partition

variable {α β : Type*} (G : Graph α β)

/-- The set $I_V$ of isolated vertices of `G` (vertices with empty incidence set). -/
def isolatedVertices : Set V(G) := {x : V(G) | G.incidenceSet x.1 = ∅}

/-- The isolated vertex count $m_{is} = |I_V|$. -/
noncomputable def isolatedVertexCount : ℕ := (isolatedVertices G).ncard

/-- The set $I_E$ of isolated edges of `G` (edges whose incident vertices all have degree $1$). -/
def isolatedEdges : Set E(G) := {e : E(G) | ∀ x, G.Inc e.1 x → G.degree x = 1}

/-- The set $\varepsilon(I_E)$ of vertices incident to an isolated edge. -/
def isolatedEdgeEndpoints : Set V(G) := {x : V(G) | ∃ e ∈ isolatedEdges G, G.Inc e.1 x.1}

/-- The set $V_\gamma = V \setminus (I_V \cup \varepsilon(I_E))$ of non-isolated vertices. -/
def nonIsolatedVertices : Set V(G) :=
  {x : V(G) | x ∉ isolatedVertices G ∧ x ∉ isolatedEdgeEndpoints G}

lemma mem_isolatedVertices_iff (x : V(G)) : x ∈ isolatedVertices G ↔ G.incidenceSet x.1 = ∅ := by
  rfl

lemma mem_isolatedEdges_iff (e : E(G)) :
    e ∈ isolatedEdges G ↔ ∀ x, G.Inc e.1 x → G.degree x = 1 := by rfl

lemma mem_isolatedEdgeEndpoints_iff (x : V(G)) :
    x ∈ isolatedEdgeEndpoints G ↔ ∃ e ∈ isolatedEdges G, G.Inc e.1 x.1 := by rfl

lemma mem_nonIsolatedVertices_iff (x : V(G)) :
    x ∈ nonIsolatedVertices G ↔ x ∉ isolatedVertices G ∧ x ∉ isolatedEdgeEndpoints G := by rfl

private lemma isLink_of_inc_of_ne {G : Graph α β} {e : β} {x y : α}
    (hx : G.Inc e x) (hy : G.Inc e y) (hne : x ≠ y) : G.IsLink e x y :=
  (hy.eq_or_eq_of_isLink hx.isLink_other).elim (fun h ↦ absurd h.symm hne) (· ▸ hx.isLink_other)

private lemma incidenceSet_eq_singleton_iff_degree_eq_one [G.Loopless] [Finite E(G)] {e : β}
    {x : α} (hinc : G.Inc e x) : G.degree x = 1 ↔ G.incidenceSet x = {e} := by
  have hdeg : G.degree x = (G.incidenceSet x).ncard := by
    rw [Graph.degree_eq_ncard_add_ncard_of_finite, show G.loopSet x = ∅ by ext e'; simp,
      Set.ncard_empty, add_zero]
  rw [hdeg]
  refine ⟨fun h1 ↦ ?_, fun h ↦ by rw [h, Set.ncard_singleton]⟩
  rcases Set.ncard_eq_one.mp h1 with ⟨e', he'⟩
  have hmem : e ∈ G.incidenceSet x := hinc
  rw [he', Set.mem_singleton_iff] at hmem; rw [he', hmem]

/-- Characterization of isolated edges via the two endpoints of a link. -/
theorem mem_isolatedEdges_iff_of_isLink {e : E(G)} {x y : α} (hlink : G.IsLink e.1 x y) :
    e ∈ isolatedEdges G ↔ G.degree x = 1 ∧ G.degree y = 1 :=
  ⟨fun h ↦ ⟨h x hlink.inc_left, h y hlink.inc_right⟩,
    fun ⟨hx, hy⟩ _ hz ↦ (hz.eq_or_eq_of_isLink hlink).elim (· ▸ hx) (· ▸ hy)⟩

/-- Characterization of isolated edges via singleton incidence sets at both endpoints. -/
theorem mem_isolatedEdges_iff_incidenceSet_of_isLink [G.Loopless] [Finite E(G)] {e : E(G)}
    {x y : α} (hlink : G.IsLink e.1 x y) :
    e ∈ isolatedEdges G ↔ G.incidenceSet x = {e.1} ∧ G.incidenceSet y = {e.1} := by
  rw [mem_isolatedEdges_iff_of_isLink G hlink,
    incidenceSet_eq_singleton_iff_degree_eq_one G hlink.inc_left,
    incidenceSet_eq_singleton_iff_degree_eq_one G hlink.inc_right]

/-- A vertex is isolated iff $\gamma(x) = 1$. -/
theorem gamma_eq_one_iff_mem_isolatedVertices [Finite E(G)] (x : V(G)) :
    gamma G x = 1 ↔ x ∈ isolatedVertices G := gamma_eq_one_iff_incidenceSet_empty G x

/-- If $x \in I_V$, then $\gamma(x) = 1$. -/
theorem gamma_eq_one_of_mem_isolatedVertices [Finite E(G)] {x : V(G)}
    (hx : x ∈ isolatedVertices G) : gamma G x = 1 :=
  (gamma_eq_one_iff_mem_isolatedVertices G x).mpr hx

/-- If $e \in I_E$ is incident to $x$, then $\gamma(x) = e$. -/
theorem gamma_eq_edgeGen_of_mem_isolatedEdges [G.Loopless] [Finite E(G)] {e : E(G)}
    (he : e ∈ isolatedEdges G) {x : V(G)} (hinc : G.Inc e.1 x.1) : gamma G x = edgeGen e := by
  have hsing := (incidenceSet_eq_singleton_iff_degree_eq_one G hinc).mp (he x.1 hinc)
  refine edgeGroup_ext_support (Finset.ext fun e' ↦ ?_)
  rw [mem_edgeSupport_gamma_iff, edgeSupport_edgeGen, Finset.mem_singleton]
  change e'.1 ∈ G.incidenceSet x.1 ↔ e' = e
  rw [hsing, Set.mem_singleton_iff, Subtype.ext_iff]

/-- For an isolated edge $e \in I_E$, $\gamma(x) = e$ iff $e$ is incident to $x$. -/
theorem gamma_eq_edgeGen_iff_inc_of_mem_isolatedEdges [G.Loopless] [Finite E(G)] {e : E(G)}
    (he : e ∈ isolatedEdges G) (x : V(G)) : gamma G x = edgeGen e ↔ G.Inc e.1 x.1 :=
  ⟨fun h ↦ (mem_edgeSupport_gamma_iff G x e).mp (by rw [h, edgeSupport_edgeGen]; simp),
    gamma_eq_edgeGen_of_mem_isolatedEdges G he⟩

/-- Every edge of a loopless graph has exactly 2 endpoints in $V(\Gamma)$. -/
theorem isolatedEdge_two_endpoints [G.Loopless] (e : E(G)) :
    Nat.card {x : V(G) | G.Inc e.1 x.1} = 2 := by
  rcases G.exists_isLink_of_mem_edgeSet e.2 with ⟨x, y, hlink⟩
  have hne : (⟨x, hlink.left_mem⟩ : V(G)) ≠ ⟨y, hlink.right_mem⟩ := fun h ↦
    hlink.ne (congrArg Subtype.val h)
  have hset : {z : V(G) | G.Inc e.1 z.1} = {⟨x, hlink.left_mem⟩, ⟨y, hlink.right_mem⟩} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    exact ⟨fun hz ↦ hz.eq_or_eq_of_isLink hlink,
      fun h ↦ h.elim (· ▸ hlink.inc_left) (· ▸ hlink.inc_right)⟩
  rw [Nat.card_coe_set_eq, hset, Set.ncard_pair hne]

private lemma isolatedEdge_unique_of_inc [G.Loopless] [Finite E(G)] {e₁ e₂ : E(G)}
    (he₁ : e₁ ∈ isolatedEdges G) {x : V(G)} (h₁ : G.Inc e₁.1 x.1) (h₂ : G.Inc e₂.1 x.1) :
    e₁ = e₂ := by
  have hsing := (incidenceSet_eq_singleton_iff_degree_eq_one G h₁).mp (he₁ x.1 h₁)
  have hmem : e₂.1 ∈ G.incidenceSet x.1 := h₂
  rw [hsing, Set.mem_singleton_iff] at hmem; exact Subtype.ext hmem.symm

/-- The isolated vertices and isolated-edge endpoints are disjoint. -/
theorem disjoint_isolatedVertices_isolatedEdgeEndpoints :
    Disjoint (isolatedVertices G) (isolatedEdgeEndpoints G) :=
  Set.disjoint_left.mpr fun x hx ⟨e, _, hinc⟩ ↦ by
    have hmem : e.1 ∈ G.incidenceSet x.1 := hinc; rw [hx] at hmem; exact hmem

/-- For $x \in V_\gamma$, $\gamma(x) \neq 1$. -/
theorem gamma_ne_one_of_mem_nonIsolatedVertices [Finite E(G)] {x : V(G)}
    (hx : x ∈ nonIsolatedVertices G) : gamma G x ≠ 1 := fun h ↦
  hx.1 ((gamma_eq_one_iff_mem_isolatedVertices G x).mp h)

/-- For $x \in V_\gamma$ and $e \in I_E$, $\gamma(x) \neq e$. -/
theorem gamma_ne_edgeGen_of_mem_nonIsolatedVertices [G.Loopless] [Finite E(G)] {x : V(G)}
    (hx : x ∈ nonIsolatedVertices G) {e : E(G)} (he : e ∈ isolatedEdges G) :
    gamma G x ≠ edgeGen e := fun h ↦
  hx.2 ⟨e, he, (gamma_eq_edgeGen_iff_inc_of_mem_isolatedEdges G he x).mp h⟩

/-- The incidence map $\gamma$ is injective on the non-isolated vertex set $V_\gamma$. -/
theorem gamma_injOn_nonIsolatedVertices [G.Simple] [Finite E(G)] :
    Set.InjOn (gamma G) (nonIsolatedVertices G) := by
  intro x hx y hy hxy; by_contra hne
  have hne_val : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
  by_cases hadj : G.Adj x.1 y.1
  · rcases hadj with ⟨e, hlink⟩
    have he_not_iso : ¬ (G.degree x.1 = 1 ∧ G.degree y.1 = 1) :=
      (mem_isolatedEdges_iff_of_isLink G hlink).not.mp
        fun hiso ↦ hx.2 ⟨⟨e, hlink.edge_mem⟩, hiso, hlink.inc_left⟩
    have hpos : ∀ {z : V(G)}, G.Inc e z.1 → 0 < G.degree z.1 := fun {z} hz ↦ by
      rw [← card_edgeSupport_gamma G z, Finset.card_pos]
      exact ⟨⟨e, hlink.edge_mem⟩, (mem_edgeSupport_gamma_iff G z _).mpr hz⟩
    have hpx := hpos hlink.inc_left; have hpy := hpos hlink.inc_right
    have hdeg : ∀ {u v : V(G)}, gamma G u = gamma G v → G.IsLink e u.1 v.1 →
        u.1 ≠ v.1 → 2 ≤ G.degree u.1 → False := fun {u v} huv hlv hne' hu2 ↦ by
      rw [← card_edgeSupport_gamma G u] at hu2
      rcases Finset.exists_mem_ne (by omega : 1 < (edgeSupport (gamma G u)).card)
        (⟨e, hlink.edge_mem⟩ : E(G)) with ⟨e', he'_mem, he'_ne⟩
      exact he'_ne (Subtype.ext ((isLink_of_inc_of_ne
        ((mem_edgeSupport_gamma_iff G u e').mp he'_mem)
        ((mem_edgeSupport_gamma_iff G v e').mp (huv ▸ he'_mem)) hne').eq hlv))
    rcases (by omega : 2 ≤ G.degree x.1 ∨ 2 ≤ G.degree y.1) with hx2 | hy2
    · exact hdeg hxy hlink hne_val hx2
    · exact hdeg hxy.symm hlink.symm hne_val.symm hy2
  · rcases Set.nonempty_iff_ne_empty.mpr hx.1 with ⟨e, hinc_x⟩
    exact hadj ⟨e, isLink_of_inc_of_ne hinc_x
      ((mem_edgeSupport_gamma_iff G y ⟨e, hinc_x.edge_mem⟩).mp
        (hxy ▸ (mem_edgeSupport_gamma_iff G x ⟨e, hinc_x.edge_mem⟩).mpr hinc_x)) hne_val⟩

end Partition

/-! ### Canonical decomposition, multiplicities, and vertex-count identity -/

section CanonicalDecomposition

variable {α β : Type*} (G : Graph α β)

private noncomputable def isolatedEdgePair (e : isolatedEdges G) :
    {p : V(G) × V(G) // G.IsLink e.1.1 p.1.1 p.2.1} :=
  let hlink := Classical.choose_spec (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.1.2))
  ⟨(⟨_, hlink.left_mem⟩, ⟨_, hlink.right_mem⟩), hlink⟩

private lemma isolatedEdgePair_fst_ne_snd [G.Loopless] (e : isolatedEdges G) :
    (isolatedEdgePair G e).1.1 ≠ (isolatedEdgePair G e).1.2 := fun h ↦
  (isolatedEdgePair G e).2.ne (congrArg Subtype.val h)

private lemma isolatedEdgePair_mem (e : isolatedEdges G) (b : Bool) :
    (if b then (isolatedEdgePair G e).1.2 else (isolatedEdgePair G e).1.1) ∈
      isolatedEdgeEndpoints G :=
  b.casesOn ⟨e.1, e.2, (isolatedEdgePair G e).2.inc_left⟩
    ⟨e.1, e.2, (isolatedEdgePair G e).2.inc_right⟩

private noncomputable def isolatedEdgeEndpointsEquiv [G.Loopless] [Finite E(G)] :
    isolatedEdgeEndpoints G ≃ isolatedEdges G × Bool := by
  classical
  refine
    { toFun := fun x ↦
        let e : isolatedEdges G := ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩
        (e, decide (x.1 = (isolatedEdgePair G e).1.2))
      invFun := fun ⟨e, b⟩ ↦
        ⟨if b then (isolatedEdgePair G e).1.2 else (isolatedEdgePair G e).1.1,
          isolatedEdgePair_mem G e b⟩
      left_inv := fun x ↦ Subtype.ext ?_, right_inv := fun ⟨e, b⟩ ↦ ?_ }
  · set e : isolatedEdges G := ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩
    change (if decide (x.1 = (isolatedEdgePair G e).1.2) then (isolatedEdgePair G e).1.2
      else (isolatedEdgePair G e).1.1) = x.1
    rcases (Classical.choose_spec x.2).2.eq_or_eq_of_isLink (isolatedEdgePair G e).2 with h1 | h2
    · have hx1 : x.1 = (isolatedEdgePair G e).1.1 := Subtype.ext h1
      rw [decide_eq_false (hx1 ▸ isolatedEdgePair_fst_ne_snd G e)]; exact hx1.symm
    · have hx2 : x.1 = (isolatedEdgePair G e).1.2 := Subtype.ext h2
      rw [decide_eq_true hx2]; exact hx2.symm
  · dsimp only
    set p_b : isolatedEdgeEndpoints G :=
      ⟨if b then (isolatedEdgePair G e).1.2 else (isolatedEdgePair G e).1.1,
        isolatedEdgePair_mem G e b⟩
    have hspec := Classical.choose_spec p_b.2
    have hinc_b : G.Inc e.1.1 p_b.1.1 := by
      cases b
      · exact (isolatedEdgePair G e).2.inc_left
      · exact (isolatedEdgePair G e).2.inc_right
    have he' : (⟨Classical.choose p_b.2, hspec.1⟩ : isolatedEdges G) = e :=
      Subtype.ext (isolatedEdge_unique_of_inc G hspec.1 hspec.2 hinc_b)
    refine Prod.ext he' ?_
    dsimp only; rw [congrArg (fun u : isolatedEdges G ↦ (isolatedEdgePair G u).1.2) he']
    cases b <;> [exact decide_eq_false (isolatedEdgePair_fst_ne_snd G e); simp]

private noncomputable def vertexPartitionEquiv [G.Loopless] [Finite E(G)] :
    V(G) ≃ isolatedVertices G ⊕ (isolatedEdges G × Bool) ⊕ nonIsolatedVertices G := by
  classical
  let split3 : V(G) ≃ isolatedVertices G ⊕ isolatedEdgeEndpoints G ⊕ nonIsolatedVertices G :=
    { toFun := fun x ↦
        if hx1 : x ∈ isolatedVertices G then Sum.inl ⟨x, hx1⟩
        else if hx2 : x ∈ isolatedEdgeEndpoints G then Sum.inr (Sum.inl ⟨x, hx2⟩)
        else Sum.inr (Sum.inr ⟨x, hx1, hx2⟩)
      invFun := fun s ↦ match s with
        | Sum.inl x => x.1 | Sum.inr (Sum.inl x) => x.1 | Sum.inr (Sum.inr x) => x.1
      left_inv := fun x ↦ by
        by_cases hx1 : x ∈ isolatedVertices G
        · simp [hx1]
        · by_cases hx2 : x ∈ isolatedEdgeEndpoints G <;> simp [hx1, hx2]
      right_inv := fun s ↦ by
        rcases s with x | x | x
        · simp [x.2]
        · simp [Set.disjoint_right.mp (disjoint_isolatedVertices_isolatedEdgeEndpoints G) x.2, x.2]
        · simp [x.2.1, x.2.2] }
  exact split3.trans (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (isolatedEdgeEndpointsEquiv G) (Equiv.refl _)))

/-- The vertex-count identity $|V(\Gamma)| = |I_V| + 2 |I_E| + |V_\gamma|$. -/
theorem card_vertexSet_eq_isolated_add_two_mul_isolatedEdges_add_nonIsolated
    [G.Simple] [Finite V(G)] [Finite E(G)] :
    Nat.card V(G) =
      Nat.card (isolatedVertices G) + 2 * Nat.card (isolatedEdges G) +
        Nat.card (nonIsolatedVertices G) := by
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [Nat.card_congr (vertexPartitionEquiv G), Nat.card_sum, Nat.card_sum, Nat.card_prod,
    hbool, mul_comm, add_assoc]

/-- Canonical decomposition of the $R$-module $\mathbb{V}(\Gamma)$ into pairwise non-isomorphic
principal ideals. -/
noncomputable def canonicalDecompositionEquiv (p : ℕ) [Fact p.Prime] [G.Simple] [Finite E(G)] :
    GraphModule p G ≃ₗ[GroupAlgebra p E(G)]
      ((isolatedVertices G →₀ xiIdeal p (1 : EdgeGroup E(G))) ×
        (DirectSum (isolatedEdges G) fun e ↦
          xiIdeal p (edgeGen e.1) × xiIdeal p (edgeGen e.1)) ×
        (DirectSum (nonIsolatedVertices G) fun x ↦ xiIdeal p (gamma G x.1))) := by
  classical
  let R := GroupAlgebra p E(G)
  let stratumElem :
      isolatedVertices G ⊕ (isolatedEdges G × Bool) ⊕ nonIsolatedVertices G → EdgeGroup E(G)
    | Sum.inl _ => 1 | Sum.inr (Sum.inl q) => edgeGen q.1.1 | Sum.inr (Sum.inr x) => gamma G x.1
  have hgamma : ∀ x : V(G), gamma G x = stratumElem (vertexPartitionEquiv G x) := fun x ↦ by
    have hx := (vertexPartitionEquiv G).symm_apply_apply x
    rcases hs : vertexPartitionEquiv G x with y | ⟨e, b⟩ | z
    · rw [hs] at hx; change y.1 = x at hx; rw [← hx]
      exact gamma_eq_one_of_mem_isolatedVertices G y.2
    · rw [hs] at hx
      change (if b then (isolatedEdgePair G e).1.2 else (isolatedEdgePair G e).1.1) = x at hx
      rw [← hx]
      exact b.casesOn
        (gamma_eq_edgeGen_of_mem_isolatedEdges G e.2 (isolatedEdgePair G e).2.inc_left)
        (gamma_eq_edgeGen_of_mem_isolatedEdges G e.2 (isolatedEdgePair G e).2.inc_right)
    · rw [hs] at hx; change z.1 = x at hx; rw [← hx]
  exact (graphModuleEquivDirectSum p G).trans <|
    (directSumXiCongr p (vertexPartitionEquiv G) (gamma G) stratumElem hgamma).trans <|
    (directSumSumEquiv R (fun s ↦ xiIdeal p (stratumElem s))).trans <|
    LinearEquiv.prodCongr
      (finsuppLEquivDirectSum R (xiIdeal p (1 : EdgeGroup E(G))) (isolatedVertices G)).symm
      ((directSumSumEquiv R (fun s ↦ xiIdeal p (stratumElem (Sum.inr s)))).trans <|
        LinearEquiv.prodCongr
          (directSumProdBoolEquiv R (fun e : isolatedEdges G ↦ xiIdeal p (edgeGen e.1)))
          (LinearEquiv.refl R _))

/-- The canonical index map sending each stratum component to its element of
$\mathbb{E}(\Gamma)$. -/
noncomputable def canonicalStratumElement [Finite E(G)] :
    Unit ⊕ isolatedEdges G ⊕ nonIsolatedVertices G → EdgeGroup E(G)
  | Sum.inl () => 1 | Sum.inr (Sum.inl e) => edgeGen e.1 | Sum.inr (Sum.inr x) => gamma G x.1

/-- Distinct strata in the canonical decomposition map to distinct elements of
$\mathbb{E}(\Gamma)$. -/
theorem canonicalStratumElement_injective [G.Simple] [Finite E(G)] :
    Function.Injective (canonicalStratumElement G) := by
  rintro (⟨⟩ | e₁ | x₁) (⟨⟩ | e₂ | x₂) h
  · rfl
  · exact absurd h.symm (edgeGen_ne_one e₂.1)
  · exact absurd h.symm (gamma_ne_one_of_mem_nonIsolatedVertices G x₂.2)
  · exact absurd h (edgeGen_ne_one e₁.1)
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (edgeGen_injective h))
  · exact absurd h.symm (gamma_ne_edgeGen_of_mem_nonIsolatedVertices G x₂.2 e₁.2)
  · exact absurd h (gamma_ne_one_of_mem_nonIsolatedVertices G x₁.2)
  · exact absurd h (gamma_ne_edgeGen_of_mem_nonIsolatedVertices G x₁.2 e₂.2)
  · exact congrArg (Sum.inr ∘ Sum.inr)
      (Subtype.ext (gamma_injOn_nonIsolatedVertices G x₁.2 x₂.2 h))

/-- For an odd prime $p$, distinct strata correspond to non-isomorphic simple $R$-modules. -/
theorem canonicalStratum_not_nonempty_linearEquiv {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    [G.Simple] [Finite E(G)] {i j : Unit ⊕ isolatedEdges G ⊕ nonIsolatedVertices G} (hij : i ≠ j) :
    ¬ Nonempty
      (xiIdeal p (canonicalStratumElement G i) ≃ₗ[GroupAlgebra p E(G)]
        xiIdeal p (canonicalStratumElement G j)) := by
  rw [xiIdeal_linearEquiv_iff hp]; exact fun h ↦ hij (canonicalStratumElement_injective G h)

/-- The multiplicity $m_a = |\{x \in V(\Gamma) : \gamma(x) = a\}|$ of $(\xi_a)$ in
$\mathbb{V}(\Gamma)$. -/
noncomputable def canonicalMultiplicity [Finite V(G)] [Finite E(G)] (a : EdgeGroup E(G)) : ℕ := by
  classical
  let : Fintype V(G) := Fintype.ofFinite V(G)
  exact (Finset.univ.filter (fun x : V(G) ↦ gamma G x = a)).card

theorem canonicalMultiplicity_eq_natCard [Finite V(G)] [Finite E(G)] (a : EdgeGroup E(G)) :
    canonicalMultiplicity G a = Nat.card {x : V(G) // gamma G x = a} := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  rw [canonicalMultiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext x; simp

theorem canonicalMultiplicity_one [Finite V(G)] [Finite E(G)] :
    canonicalMultiplicity G 1 = Nat.card (isolatedVertices G) := by
  rw [canonicalMultiplicity_eq_natCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight (gamma_eq_one_iff_mem_isolatedVertices G))

theorem canonicalMultiplicity_edgeGen_of_mem_isolatedEdges [G.Loopless] [Finite V(G)] [Finite E(G)]
    {e : E(G)} (he : e ∈ isolatedEdges G) : canonicalMultiplicity G (edgeGen e) = 2 := by
  rw [canonicalMultiplicity_eq_natCard, ← isolatedEdge_two_endpoints G e]
  exact Nat.card_congr
    (Equiv.subtypeEquivRight (gamma_eq_edgeGen_iff_inc_of_mem_isolatedEdges G he))

theorem canonicalMultiplicity_gamma_of_mem_nonIsolatedVertices [G.Simple] [Finite V(G)]
    [Finite E(G)] {x : V(G)} (hx : x ∈ nonIsolatedVertices G) :
    canonicalMultiplicity G (gamma G x) = 1 := by
  rw [canonicalMultiplicity_eq_natCard]
  have huniq : ∀ y : V(G), gamma G y = gamma G x ↔ y = x := fun y ↦
    ⟨fun hy ↦ gamma_injOn_nonIsolatedVertices G
        ⟨fun h1 ↦ gamma_ne_one_of_mem_nonIsolatedVertices G hx
            (hy ▸ gamma_eq_one_of_mem_isolatedVertices G h1),
         fun ⟨e, he, hinc⟩ ↦ gamma_ne_edgeGen_of_mem_nonIsolatedVertices G hx he
            (hy ▸ gamma_eq_edgeGen_of_mem_isolatedEdges G he hinc)⟩
        hx hy,
      (· ▸ rfl)⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight huniq)]; exact Nat.card_unique

theorem canonicalMultiplicity_eq_zero [G.Simple] [Finite V(G)] [Finite E(G)]
    {a : EdgeGroup E(G)} (h1 : a ≠ 1) (h2 : ∀ e ∈ isolatedEdges G, a ≠ edgeGen e)
    (h3 : ∀ x ∈ nonIsolatedVertices G, a ≠ gamma G x) : canonicalMultiplicity G a = 0 := by
  rw [canonicalMultiplicity_eq_natCard]
  have : IsEmpty {x : V(G) // gamma G x = a} := ⟨fun ⟨x, hx⟩ ↦ by
    by_cases hx1 : x ∈ isolatedVertices G
    · exact h1 (hx.symm.trans (gamma_eq_one_of_mem_isolatedVertices G hx1))
    · by_cases hx2 : x ∈ isolatedEdgeEndpoints G
      · rcases hx2 with ⟨e, he, hinc⟩
        exact h2 e he (hx.symm.trans (gamma_eq_edgeGen_of_mem_isolatedEdges G he hinc))
      · exact h3 x ⟨hx1, hx2⟩ hx.symm⟩
  simp

private lemma canonicalMultiplicity_trichotomy [G.Simple] [Finite V(G)] [Finite E(G)]
    {a : EdgeGroup E(G)} (ha : a ≠ 1) :
    (canonicalMultiplicity G a = 2 ∧ ∃ e ∈ isolatedEdges G, a = edgeGen e) ∨
      (canonicalMultiplicity G a = 1 ∧ ∃ x ∈ nonIsolatedVertices G, a = gamma G x) ∨
      (canonicalMultiplicity G a = 0 ∧ (∀ e ∈ isolatedEdges G, a ≠ edgeGen e) ∧
        ∀ x ∈ nonIsolatedVertices G, a ≠ gamma G x) := by
  by_cases h2 : ∃ e ∈ isolatedEdges G, a = edgeGen e
  · rcases h2 with ⟨e, he, rfl⟩
    exact Or.inl ⟨canonicalMultiplicity_edgeGen_of_mem_isolatedEdges G he, e, he, rfl⟩
  · push Not at h2
    by_cases h3 : ∃ x ∈ nonIsolatedVertices G, a = gamma G x
    · rcases h3 with ⟨x, hx, rfl⟩
      exact Or.inr (Or.inl
        ⟨canonicalMultiplicity_gamma_of_mem_nonIsolatedVertices G hx, x, hx, rfl⟩)
    · push Not at h3; exact Or.inr (Or.inr ⟨canonicalMultiplicity_eq_zero G ha h2 h3, h2, h3⟩)

theorem canonicalMultiplicity_le_two [G.Simple] [Finite V(G)] [Finite E(G)]
    {a : EdgeGroup E(G)} (ha : a ≠ 1) : canonicalMultiplicity G a ≤ 2 := by
  rcases canonicalMultiplicity_trichotomy G ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem canonicalMultiplicity_eq_two_iff [G.Simple] [Finite V(G)] [Finite E(G)]
    {a : EdgeGroup E(G)} (ha : a ≠ 1) :
    canonicalMultiplicity G a = 2 ↔ ∃ e ∈ isolatedEdges G, a = edgeGen e :=
  ⟨fun hm ↦ by
    rcases canonicalMultiplicity_trichotomy G ha with ⟨_, hex⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | exact hex | omega,
   fun ⟨e, he, h⟩ ↦ h ▸ canonicalMultiplicity_edgeGen_of_mem_isolatedEdges G he⟩

theorem canonicalMultiplicity_eq_one_iff [G.Simple] [Finite V(G)] [Finite E(G)]
    {a : EdgeGroup E(G)} (ha : a ≠ 1) :
    canonicalMultiplicity G a = 1 ↔ ∃ x ∈ nonIsolatedVertices G, a = gamma G x :=
  ⟨fun hm ↦ by
    rcases canonicalMultiplicity_trichotomy G ha with ⟨h, _⟩ | ⟨_, hex⟩ | ⟨h, _⟩ <;>
      first | exact hex | omega,
   fun ⟨x, hx, h⟩ ↦ h ▸ canonicalMultiplicity_gamma_of_mem_nonIsolatedVertices G hx⟩

theorem canonicalMultiplicity_le_card_vertexSet [Finite V(G)] [Finite E(G)]
    (a : EdgeGroup E(G)) : canonicalMultiplicity G a ≤ Nat.card V(G) := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  rw [canonicalMultiplicity, Nat.card_eq_fintype_card]; exact Finset.card_le_univ _

end CanonicalDecomposition

/-! ### `m`-graph versions of $(\xi_u)$, direct sums, and multiplicities -/

section MGraphDecomposition

variable {α : Type*} {m : ℕ}

/-- Alias for $\xi_u$ in the common group algebra $R_m = \overline{\mathbb{F}}_p[\mathbb{E}_m]$. -/
noncomputable abbrev mXi (p : ℕ) [Fact p.Prime] (u : EdgeGroup (Fin m)) : GroupAlgebra p (Fin m) :=
  xi p u

/-- Alias for the principal ideal $(\xi_u) \subseteq R_m$. -/
noncomputable abbrev mXiIdeal (p : ℕ) [Fact p.Prime] (u : EdgeGroup (Fin m)) :
    Ideal (GroupAlgebra p (Fin m)) :=
  xiIdeal p u

/-- Vertex direct-sum decomposition
$\mathbb{V}(\Gamma_m) \simeq \bigoplus_{x \in V(\Gamma_m)} (\xi_{\gamma(x)})$ over $R_m$. -/
noncomputable def mGraphModuleEquivDirectSum (p : ℕ) [Fact p.Prime] (G : Graph α (Fin m)) :
    MGraphModule p G ≃ₗ[GroupAlgebra p (Fin m)]
      (DirectSum V(G) fun x ↦ xiIdeal p (mGamma G x)) :=
  diagAsModuleEquivDirectSum (mGraphRep p G) (mGamma G)
    (fun a y ↦ mGraphRep_apply_single p G a y 1)

/-- The multiplicity $m_a = |\{x \in V(\Gamma_m) : \gamma(x) = a\}|$ of $(\xi_a)$ in the
$R_m$-module $\mathbb{V}(\Gamma_m)$ for an `m`-graph. -/
noncomputable def mCanonicalMultiplicity (G : Graph α (Fin m)) [Finite V(G)]
    (a : EdgeGroup (Fin m)) : ℕ := by
  classical
  let : Fintype V(G) := Fintype.ofFinite V(G)
  exact (Finset.univ.filter (fun x : V(G) ↦ mGamma G x = a)).card

theorem mCanonicalMultiplicity_eq_natCard (G : Graph α (Fin m)) [Finite V(G)]
    (a : EdgeGroup (Fin m)) :
    mCanonicalMultiplicity G a = Nat.card {x : V(G) // mGamma G x = a} := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  rw [mCanonicalMultiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext x; simp

/-- Compatibility of `mCanonicalMultiplicity` and `canonicalMultiplicity` via `edgeGroupCongr`. -/
theorem mCanonicalMultiplicity_eq_canonicalMultiplicity {G : Graph α (Fin m)} (hG : IsMGraph G)
    [Finite V(G)] (a : EdgeGroup E(G)) :
    mCanonicalMultiplicity G (edgeGroupCongr (mEdgeSetEquiv hG) a) =
      canonicalMultiplicity G a := by
  rw [mCanonicalMultiplicity_eq_natCard, canonicalMultiplicity_eq_natCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
    rw [← edgeGroupCongr_gamma_eq_mGamma hG x]
    exact (edgeGroupCongr (mEdgeSetEquiv hG)).injective.eq_iff)

private lemma mCanonicalMultiplicity_eq_symm {G : Graph α (Fin m)} (hG : IsMGraph G) [Finite V(G)]
    (a : EdgeGroup (Fin m)) :
    mCanonicalMultiplicity G a =
      canonicalMultiplicity G ((edgeGroupCongr (mEdgeSetEquiv hG)).symm a) := by
  rw [← mCanonicalMultiplicity_eq_canonicalMultiplicity hG, MulEquiv.apply_symm_apply]

theorem mCanonicalMultiplicity_one {G : Graph α (Fin m)} (hG : IsMGraph G) [Finite V(G)] :
    mCanonicalMultiplicity G 1 = Nat.card (isolatedVertices G) := by
  rw [mCanonicalMultiplicity_eq_symm hG, map_one, canonicalMultiplicity_one]

theorem mCanonicalMultiplicity_edgeGen_of_mem_isolatedEdges {G : Graph α (Fin m)} [G.Loopless]
    (hG : IsMGraph G) [Finite V(G)] {e : E(G)} (he : e ∈ isolatedEdges G) :
    mCanonicalMultiplicity G (edgeGen e.1) = 2 := by
  rw [show edgeGen e.1 = edgeGroupCongr (mEdgeSetEquiv hG) (edgeGen e) by simp,
    mCanonicalMultiplicity_eq_canonicalMultiplicity hG,
    canonicalMultiplicity_edgeGen_of_mem_isolatedEdges G he]

theorem mCanonicalMultiplicity_mGamma_of_mem_nonIsolatedVertices {G : Graph α (Fin m)} [G.Simple]
    (hG : IsMGraph G) [Finite V(G)] {x : V(G)} (hx : x ∈ nonIsolatedVertices G) :
    mCanonicalMultiplicity G (mGamma G x) = 1 := by
  rw [← edgeGroupCongr_gamma_eq_mGamma hG x, mCanonicalMultiplicity_eq_canonicalMultiplicity hG,
    canonicalMultiplicity_gamma_of_mem_nonIsolatedVertices G hx]

theorem mCanonicalMultiplicity_le_two {G : Graph α (Fin m)} [G.Simple] (hG : IsMGraph G)
    [Finite V(G)] {a : EdgeGroup (Fin m)} (ha : a ≠ 1) : mCanonicalMultiplicity G a ≤ 2 := by
  rw [mCanonicalMultiplicity_eq_symm hG]; exact canonicalMultiplicity_le_two G (by simpa using ha)

theorem mCanonicalMultiplicity_eq_two_iff {G : Graph α (Fin m)} [G.Simple] (hG : IsMGraph G)
    [Finite V(G)] {a : EdgeGroup (Fin m)} (ha : a ≠ 1) :
    mCanonicalMultiplicity G a = 2 ↔ ∃ e ∈ isolatedEdges G, a = edgeGen e.1 := by
  let φ := edgeGroupCongr (mEdgeSetEquiv hG)
  rw [mCanonicalMultiplicity_eq_symm hG, canonicalMultiplicity_eq_two_iff G (by simpa using ha)]
  exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, by simpa [φ] using congrArg φ h⟩,
    fun ⟨e, he, h⟩ ↦ ⟨e, he, φ.injective (by simpa [φ] using h)⟩⟩

theorem mCanonicalMultiplicity_eq_one_iff {G : Graph α (Fin m)} [G.Simple] (hG : IsMGraph G)
    [Finite V(G)] {a : EdgeGroup (Fin m)} (ha : a ≠ 1) :
    mCanonicalMultiplicity G a = 1 ↔ ∃ x ∈ nonIsolatedVertices G, a = mGamma G x := by
  let φ := edgeGroupCongr (mEdgeSetEquiv hG)
  rw [mCanonicalMultiplicity_eq_symm hG, canonicalMultiplicity_eq_one_iff G (by simpa using ha)]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by
      simpa [φ, edgeGroupCongr_gamma_eq_mGamma hG x] using congrArg φ h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, φ.injective (by
      rw [MulEquiv.apply_symm_apply, edgeGroupCongr_gamma_eq_mGamma hG x]; exact h)⟩⟩

theorem mCanonicalMultiplicity_le_card_vertexSet (G : Graph α (Fin m)) [Finite V(G)]
    (a : EdgeGroup (Fin m)) : mCanonicalMultiplicity G a ≤ Nat.card V(G) := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  rw [mCanonicalMultiplicity, Nat.card_eq_fintype_card]; exact Finset.card_le_univ _

/-- Isotypic direct-sum decomposition of $\mathbb{V}(\Gamma_m)$:
$\mathbb{V}(\Gamma_m) \simeq \bigoplus_{a \in \mathbb{E}_m} m_a (\xi_a R_m)$. -/
noncomputable def mGraphModuleEquivIsotypicDirectSum (p : ℕ) [Fact p.Prime] (G : Graph α (Fin m))
    [Finite V(G)] :
    MGraphModule p G ≃ₗ[GroupAlgebra p (Fin m)]
      (DirectSum (EdgeGroup (Fin m)) fun u ↦ Fin (mCanonicalMultiplicity G u) → xiIdeal p u) := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  let R := GroupAlgebra p (Fin m)
  let totalEquiv : V(G) ≃ Σ u : EdgeGroup (Fin m), Fin (mCanonicalMultiplicity G u) :=
    (Equiv.sigmaFiberEquiv (mGamma G)).symm.trans (Equiv.sigmaCongrRight fun u ↦
      Fintype.equivFinOfCardEq
        (by rw [mCanonicalMultiplicity_eq_natCard, Nat.card_eq_fintype_card]))
  exact (mGraphModuleEquivDirectSum p G).trans <|
    (directSumXiCongr p totalEquiv (mGamma G) Sigma.fst (fun _ ↦ rfl)).trans <|
    (DirectSum.sigmaLcurryEquiv R
      (δ := fun (u : EdgeGroup (Fin m)) (_ : Fin (mCanonicalMultiplicity G u)) ↦ xiIdeal p u)).trans
      (DirectSum.congrLinearEquiv fun u ↦
        DirectSum.linearEquivFunOnFintype R (Fin (mCanonicalMultiplicity G u))
          (fun _ ↦ xiIdeal p u))

/-- The character $\chi_{\Gamma_m}(a)$ expressed via the canonical multiplicities $m_u$:
$\chi_{\Gamma_m}(a) = \sum_{u \in \mathbb{E}_m} m_u \chi_u(a)$. -/
theorem mGraphChar_eq_finsum_mCanonicalMultiplicity (p : ℕ) [Fact p.Prime] (G : Graph α (Fin m))
    [Finite V(G)] (a : EdgeGroup (Fin m)) :
    mGraphChar p G a =
      ∑ᶠ u : EdgeGroup (Fin m),
        (mCanonicalMultiplicity G u : AlgBar p) * evalChar p (dualChar u) a := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  have : Finite (EdgeGroup (Fin m)) := finite_edgeGroup (Fin m)
  have : Fintype (EdgeGroup (Fin m)) := Fintype.ofFinite (EdgeGroup (Fin m))
  rw [mGraphChar_eq_finsum_evalChar, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := mGamma G) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const,
    nsmul_eq_mul, mCanonicalMultiplicity_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]

end MGraphDecomposition

end Papers.arxiv_2607_15287
