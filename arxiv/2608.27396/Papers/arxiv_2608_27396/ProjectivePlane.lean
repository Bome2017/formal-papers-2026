module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, Suraj Kumar Sahoo, "Sharp
   quadratic χ-binding functions for powers of bipartite graphs", arXiv:2608.27396,
   https://arxiv.org/abs/2608.27396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Combinatorics.Configuration
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# The Desarguesian Projective Plane $\mathrm{PG}(2, K)$

This module defines the points, lines, and incidence relation of the Desarguesian projective
plane $\mathrm{PG}(2, K)$ over a field $K$ as one- and two-dimensional subspaces of $K^3$ with
containment as incidence, proves its basic combinatorial and incidence properties (point and line
counts, line-point and point-line degrees, unique join lines and meet points, vector-space duality,
and satisfaction of `Configuration.ProjectivePlane`), defines arcs in $\mathrm{PG}(2, K)$, and
establishes the existence of a finite field of any prime-power order. All results are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_27396

open scoped Matrix

section Definitions

variable (K : Type*) [Field K]

/-- A point of the projective plane `PG(2, K)`: a one-dimensional subspace of `Fin 3 → K`. -/
@[ext]
structure PGPoint where
  /-- The underlying one-dimensional subspace of `Fin 3 → K`. -/
  val : Submodule K (Fin 3 → K)
  /-- The subspace has dimension one. -/
  finrank_eq : Module.finrank K val = 1

/-- A line of the projective plane `PG(2, K)`: a two-dimensional subspace of `Fin 3 → K`. -/
@[ext]
structure PGLine where
  /-- The underlying two-dimensional subspace of `Fin 3 → K`. -/
  val : Submodule K (Fin 3 → K)
  /-- The subspace has dimension two. -/
  finrank_eq : Module.finrank K val = 2

variable {K}

/-- Incidence in `PG(2, K)`: a point lies on a line iff its subspace is contained in the line's
subspace. -/
instance instMembershipPGPointPGLine : Membership (PGPoint K) (PGLine K) where
  mem l p := p.val ≤ l.val

@[simp]
theorem mem_pgLine_iff {p : PGPoint K} {l : PGLine K} : p ∈ l ↔ p.val ≤ l.val :=
  Iff.rfl

@[simp]
theorem finrank_pgPoint_val (p : PGPoint K) : Module.finrank K p.val = 1 :=
  p.finrank_eq

@[simp]
theorem finrank_pgLine_val (l : PGLine K) : Module.finrank K l.val = 2 :=
  l.finrank_eq

/-- Decidable equality on points of `PG(2, K)`. -/
noncomputable instance instDecidableEqPGPoint : DecidableEq (PGPoint K) :=
  Classical.decEq _

/-- Decidable equality on lines of `PG(2, K)`. -/
noncomputable instance instDecidableEqPGLine : DecidableEq (PGLine K) :=
  Classical.decEq _

/-- Decidable incidence between points and lines of `PG(2, K)`. -/
noncomputable instance instDecidableMemPGLine (p : PGPoint K) (l : PGLine K) :
    Decidable (p ∈ l) :=
  Classical.propDecidable _

variable (K)

/-- The type of point-line incidences `(p, l)` with `p ∈ l` in `PG(2, K)`. -/
abbrev PGIncidence : Type _ :=
  { pl : PGPoint K × PGLine K // pl.1 ∈ pl.2 }

end Definitions

section ProjectivizationEquiv

variable (K : Type*) [Field K]

/-- Points of `PG(2, K)` correspond bijectively to `Projectivization K (Fin 3 → K)`. -/
noncomputable def pgPointEquivProjectivization :
    PGPoint K ≃ Projectivization K (Fin 3 → K) where
  toFun p := Projectivization.mk'' p.val p.finrank_eq
  invFun x := ⟨x.submodule, x.finrank_submodule⟩
  left_inv p := by
    ext1
    exact Projectivization.submodule_mk'' p.val p.finrank_eq
  right_inv x := Projectivization.mk''_submodule x

@[simp]
theorem pgPointEquivProjectivization_symm_val (x : Projectivization K (Fin 3 → K)) :
    ((pgPointEquivProjectivization K).symm x).val = x.submodule := by
  rfl

/-- `PGPoint K` is finite whenever `K` is finite. -/
instance instFinitePGPoint [Finite K] : Finite (PGPoint K) :=
  Finite.of_equiv (Projectivization K (Fin 3 → K)) (pgPointEquivProjectivization K).symm

/-- `PGPoint K` has a `Fintype` instance whenever `K` is a `Fintype`. -/
noncomputable instance instFintypePGPoint [Fintype K] : Fintype (PGPoint K) :=
  Fintype.ofFinite _

end ProjectivizationEquiv

section Duality

variable (K : Type*) [Field K]

/-- Linear equivalence `Fin 3 → K ≃ₗ[K] Module.Dual K (Fin 3 → K)` induced by the standard dot
product. -/
private def dotEquiv : (Fin 3 → K) ≃ₗ[K] Module.Dual K (Fin 3 → K) where
  toFun v :=
    { toFun := fun w ↦ dotProduct v w
      map_add' := fun w₁ w₂ ↦ dotProduct_add v w₁ w₂
      map_smul' := fun c w ↦ by simp [dotProduct_smul] }
  map_add' v₁ v₂ := LinearMap.ext fun w ↦ add_dotProduct v₁ v₂ w
  map_smul' c v := LinearMap.ext fun w ↦ by simp [smul_dotProduct]
  invFun φ := fun i ↦ φ (Pi.single i 1)
  left_inv v := by
    ext i
    simp [dotProduct, Pi.single_apply]
  right_inv φ := by
    apply LinearMap.ext
    intro w
    have hw : w = ∑ i : Fin 3, w i • Pi.single i (1 : K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    simp [dotProduct, map_sum, map_smul, mul_comm]

variable {K}

private theorem dotEquiv_apply (v w : Fin 3 → K) :
    dotEquiv K v w = dotProduct v w :=
  rfl

/-- The orthogonal complement of a subspace of `Fin 3 → K` with respect to the standard dot
product. -/
private def perpSubmodule (W : Submodule K (Fin 3 → K)) : Submodule K (Fin 3 → K) :=
  W.dualAnnihilator.comap (dotEquiv K).toLinearMap

private theorem mem_perpSubmodule_iff {W : Submodule K (Fin 3 → K)} {v : Fin 3 → K} :
    v ∈ perpSubmodule W ↔ ∀ w ∈ W, dotProduct v w = 0 := by
  simp [perpSubmodule, Submodule.mem_dualAnnihilator, dotEquiv_apply]

private theorem le_perpSubmodule_iff {W₁ W₂ : Submodule K (Fin 3 → K)} :
    W₁ ≤ perpSubmodule W₂ ↔ W₂ ≤ perpSubmodule W₁ := by
  simp only [IsConcreteLE.le_iff, mem_perpSubmodule_iff]
  constructor <;> intro h x hx y hy
  · rw [dotProduct_comm]
    exact h hy x hx
  · rw [dotProduct_comm]
    exact h hy x hx

private theorem finrank_add_finrank_perpSubmodule (W : Submodule K (Fin 3 → K)) :
    Module.finrank K W + Module.finrank K (perpSubmodule W) = 3 := by
  have hmap : perpSubmodule W = Submodule.map (dotEquiv K).symm.toLinearMap W.dualAnnihilator := by
    ext v
    simp only [perpSubmodule, Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro hv
      exact ⟨dotEquiv K v, hv, (dotEquiv K).symm_apply_apply v⟩
    · rintro ⟨φ, hφ, rfl⟩
      simpa using hφ
  have hfin : Module.finrank K (perpSubmodule W) = Module.finrank K W.dualAnnihilator := by
    rw [hmap]
    exact LinearEquiv.finrank_map_eq (dotEquiv K).symm W.dualAnnihilator
  rw [hfin, Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_fin_fun]

private theorem eq_of_le_of_finrank_eq {W₁ W₂ : Submodule K (Fin 3 → K)}
    (hle : W₁ ≤ W₂) (hdim : Module.finrank K W₁ = Module.finrank K W₂) : W₁ = W₂ := by
  by_contra hne
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
  omega

private theorem perpSubmodule_perpSubmodule (W : Submodule K (Fin 3 → K)) :
    perpSubmodule (perpSubmodule W) = W := by
  have hle : W ≤ perpSubmodule (perpSubmodule W) :=
    le_perpSubmodule_iff.mp le_rfl
  have h1 := finrank_add_finrank_perpSubmodule W
  have h2 := finrank_add_finrank_perpSubmodule (perpSubmodule W)
  exact (eq_of_le_of_finrank_eq hle (by omega)).symm

private theorem perpSubmodule_le_perpSubmodule_iff {W₁ W₂ : Submodule K (Fin 3 → K)} :
    perpSubmodule W₁ ≤ perpSubmodule W₂ ↔ W₂ ≤ W₁ := by
  rw [le_perpSubmodule_iff, perpSubmodule_perpSubmodule]

/-- The dual line of a point in `PG(2, K)`, given by its orthogonal complement under the standard
dot product. -/
def dualPoint (p : PGPoint K) : PGLine K where
  val := perpSubmodule p.val
  finrank_eq := by
    have h := finrank_add_finrank_perpSubmodule p.val
    rw [p.finrank_eq] at h
    omega

/-- The dual point of a line in `PG(2, K)`, given by its orthogonal complement under the standard
dot product. -/
def dualLine (l : PGLine K) : PGPoint K where
  val := perpSubmodule l.val
  finrank_eq := by
    have h := finrank_add_finrank_perpSubmodule l.val
    rw [l.finrank_eq] at h
    omega

@[simp]
theorem dualLine_dualPoint (p : PGPoint K) : dualLine (dualPoint p) = p := by
  ext1
  exact perpSubmodule_perpSubmodule p.val

@[simp]
theorem dualPoint_dualLine (l : PGLine K) : dualPoint (dualLine l) = l := by
  ext1
  exact perpSubmodule_perpSubmodule l.val

variable (K)

/-- Vector-space duality bijection `PGPoint K ≃ PGLine K`. -/
def dualEquiv : PGPoint K ≃ PGLine K where
  toFun := dualPoint
  invFun := dualLine
  left_inv := dualLine_dualPoint
  right_inv := dualPoint_dualLine

variable {K}

@[simp]
theorem dualEquiv_apply (p : PGPoint K) : dualEquiv K p = dualPoint p := by
  rfl

@[simp]
theorem dualEquiv_symm_apply (l : PGLine K) : (dualEquiv K).symm l = dualLine l := by
  rfl

theorem dualLine_mem_dualPoint_iff {p : PGPoint K} {l : PGLine K} :
    dualLine l ∈ dualPoint p ↔ p ∈ l :=
  perpSubmodule_le_perpSubmodule_iff

theorem mem_dualPoint_iff {p q : PGPoint K} :
    p ∈ dualPoint q ↔ q ∈ dualPoint p :=
  le_perpSubmodule_iff

/-- `PGLine K` is finite whenever `K` is finite. -/
instance instFinitePGLine [Finite K] : Finite (PGLine K) :=
  Finite.of_equiv (PGPoint K) (dualEquiv K)

/-- `PGLine K` has a `Fintype` instance whenever `K` is a `Fintype`. -/
noncomputable instance instFintypePGLine [Fintype K] : Fintype (PGLine K) :=
  Fintype.ofFinite _

end Duality

section JoinAndMeet

variable {K : Type*} [Field K]

/-- The unique line joining two distinct points `p₁` and `p₂`, given by the span
`p₁.val ⊔ p₂.val`. -/
def joinLine {p₁ p₂ : PGPoint K} (h : p₁ ≠ p₂) : PGLine K where
  val := p₁.val ⊔ p₂.val
  finrank_eq := by
    have hinf : Module.finrank K ↑(p₁.val ⊓ p₂.val) = 0 := by
      have hle1 : Module.finrank K ↑(p₁.val ⊓ p₂.val) ≤ 1 := by
        simpa [p₁.finrank_eq] using Submodule.finrank_mono (inf_le_left : p₁.val ⊓ p₂.val ≤ p₁.val)
      by_contra hne0
      have heq1 : Module.finrank K ↑(p₁.val ⊓ p₂.val) = 1 := by omega
      have h1 : p₁.val ⊓ p₂.val = p₁.val :=
        eq_of_le_of_finrank_eq inf_le_left (heq1.trans p₁.finrank_eq.symm)
      have h2 : p₁.val ⊓ p₂.val = p₂.val :=
        eq_of_le_of_finrank_eq inf_le_right (heq1.trans p₂.finrank_eq.symm)
      exact h (PGPoint.ext (h1.symm.trans h2))
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq p₁.val p₂.val
    rw [p₁.finrank_eq, p₂.finrank_eq, hinf] at hmod
    omega

@[simp]
theorem joinLine_val {p₁ p₂ : PGPoint K} (h : p₁ ≠ p₂) :
    (joinLine h).val = p₁.val ⊔ p₂.val := by
  rfl

theorem left_mem_joinLine {p₁ p₂ : PGPoint K} (h : p₁ ≠ p₂) : p₁ ∈ joinLine h :=
  le_sup_left

theorem right_mem_joinLine {p₁ p₂ : PGPoint K} (h : p₁ ≠ p₂) : p₂ ∈ joinLine h :=
  le_sup_right

theorem eq_joinLine_of_mem {p₁ p₂ : PGPoint K} {l : PGLine K} (h : p₁ ≠ p₂)
    (h₁ : p₁ ∈ l) (h₂ : p₂ ∈ l) : l = joinLine h := by
  ext1
  have hle : p₁.val ⊔ p₂.val ≤ l.val := sup_le h₁ h₂
  exact (eq_of_le_of_finrank_eq hle (by rw [← joinLine_val h, (joinLine h).finrank_eq,
    l.finrank_eq])).symm

theorem joinLine_comm {p₁ p₂ : PGPoint K} (h : p₁ ≠ p₂) :
    joinLine h = joinLine h.symm := by
  ext1
  exact sup_comm p₁.val p₂.val

/-- Two distinct points in `PG(2, K)` lie on a unique common line. -/
theorem existsUnique_line_of_ne {p₁ p₂ : PGPoint K} (h : p₁ ≠ p₂) :
    ∃! l : PGLine K, p₁ ∈ l ∧ p₂ ∈ l :=
  ⟨joinLine h, ⟨left_mem_joinLine h, right_mem_joinLine h⟩,
    fun _ hl ↦ eq_joinLine_of_mem h hl.1 hl.2⟩

/-- The unique point of intersection of two distinct lines `l₁` and `l₂`, given by
`l₁.val ⊓ l₂.val`. -/
def meetPoint {l₁ l₂ : PGLine K} (h : l₁ ≠ l₂) : PGPoint K where
  val := l₁.val ⊓ l₂.val
  finrank_eq := by
    have hsup : Module.finrank K ↑(l₁.val ⊔ l₂.val) = 3 := by
      have hle3 : Module.finrank K ↑(l₁.val ⊔ l₂.val) ≤ 3 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (l₁.val ⊔ l₂.val)
      have hlt : l₁.val < l₁.val ⊔ l₂.val := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro heq
        have h21 : l₂.val ≤ l₁.val := heq ▸ le_sup_right
        exact h (PGLine.ext (eq_of_le_of_finrank_eq h21
          (l₂.finrank_eq.trans l₁.finrank_eq.symm)).symm)
      have hgt := Submodule.finrank_lt_finrank_of_lt hlt
      rw [l₁.finrank_eq] at hgt
      omega
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq l₁.val l₂.val
    rw [l₁.finrank_eq, l₂.finrank_eq, hsup] at hmod
    omega

@[simp]
theorem meetPoint_val {l₁ l₂ : PGLine K} (h : l₁ ≠ l₂) :
    (meetPoint h).val = l₁.val ⊓ l₂.val := by
  rfl

theorem meetPoint_mem_left {l₁ l₂ : PGLine K} (h : l₁ ≠ l₂) : meetPoint h ∈ l₁ :=
  inf_le_left

theorem meetPoint_mem_right {l₁ l₂ : PGLine K} (h : l₁ ≠ l₂) : meetPoint h ∈ l₂ :=
  inf_le_right

theorem eq_meetPoint_of_mem {p : PGPoint K} {l₁ l₂ : PGLine K} (h : l₁ ≠ l₂)
    (h₁ : p ∈ l₁) (h₂ : p ∈ l₂) : p = meetPoint h := by
  ext1
  have hle : p.val ≤ (meetPoint h).val := le_inf h₁ h₂
  exact eq_of_le_of_finrank_eq hle (p.finrank_eq.trans (meetPoint h).finrank_eq.symm)

theorem meetPoint_comm {l₁ l₂ : PGLine K} (h : l₁ ≠ l₂) :
    meetPoint h = meetPoint h.symm := by
  ext1
  exact inf_comm l₁.val l₂.val

/-- Two distinct lines in `PG(2, K)` meet in a unique common point. -/
theorem existsUnique_point_of_ne {l₁ l₂ : PGLine K} (h : l₁ ≠ l₂) :
    ∃! p : PGPoint K, p ∈ l₁ ∧ p ∈ l₂ :=
  ⟨meetPoint h, ⟨meetPoint_mem_left h, meetPoint_mem_right h⟩,
    fun _ hp ↦ eq_meetPoint_of_mem h hp.1 hp.2⟩

/-- Every line misses at least one point of `PG(2, K)`. -/
theorem exists_point_not_mem (l : PGLine K) : ∃ p : PGPoint K, p ∉ l := by
  have hne : l.val ≠ ⊤ := by
    intro htop
    have h := congrArg (fun W : Submodule K (Fin 3 → K) ↦ Module.finrank K W) htop
    simp [l.finrank_eq] at h
  have hex : ∃ v : Fin 3 → K, v ∉ l.val := by
    by_contra hall
    push Not at hall
    exact hne (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨v, hv⟩ := hex
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ l.val.zero_mem)
  refine ⟨⟨Submodule.span K {v}, finrank_span_singleton hv0⟩, ?_⟩
  intro hmem
  exact hv (hmem (Submodule.subset_span (Set.mem_singleton v)))

/-- Every point misses at least one line of `PG(2, K)`. -/
theorem exists_line_not_mem (p : PGPoint K) : ∃ l : PGLine K, p ∉ l := by
  obtain ⟨q, hq⟩ := exists_point_not_mem (dualPoint p)
  exact ⟨dualPoint q, fun hmem ↦ hq (mem_dualPoint_iff.mp hmem)⟩

private def mkSpanPoint (v : Fin 3 → K) (hv : v ≠ 0) : PGPoint K :=
  ⟨Submodule.span K {v}, finrank_span_singleton hv⟩

private theorem mkSpanPoint_mem_dualPoint_iff (v w : Fin 3 → K) (hv : v ≠ 0) (hw : w ≠ 0) :
    mkSpanPoint v hv ∈ dualPoint (mkSpanPoint w hw) ↔ dotProduct v w = 0 := by
  change Submodule.span K {v} ≤ perpSubmodule (Submodule.span K {w}) ↔ _
  rw [Submodule.span_singleton_le_iff_mem, mem_perpSubmodule_iff]
  constructor
  · intro h
    exact h w (Submodule.subset_span (Set.mem_singleton w))
  · intro h u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [dotProduct_smul, h, smul_zero]

/-- `(PGPoint K, PGLine K)` satisfies Mathlib's canonical `Configuration.ProjectivePlane`
axioms. -/
noncomputable instance instProjectivePlanePG :
    Configuration.ProjectivePlane (PGPoint K) (PGLine K) where
  exists_point := exists_point_not_mem
  exists_line := exists_line_not_mem
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    by_cases hp : p₁ = p₂
    · exact Or.inl hp
    · exact Or.inr ((eq_joinLine_of_mem hp h₁₁ h₂₁).trans (eq_joinLine_of_mem hp h₁₂ h₂₂).symm)
  mkPoint h := meetPoint h
  mkPoint_ax h := ⟨meetPoint_mem_left h, meetPoint_mem_right h⟩
  mkLine h := joinLine h
  mkLine_ax h := ⟨left_mem_joinLine h, right_mem_joinLine h⟩
  exists_config := by
    have he0 : (![1, 0, 0] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have he1 : (![0, 1, 0] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    have he2 : (![0, 0, 1] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
    have hu1 : (![0, 1, 1] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    have hu3 : (![1, 0, 1] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    refine ⟨mkSpanPoint ![1, 0, 0] he0, mkSpanPoint ![0, 1, 0] he1, mkSpanPoint ![0, 0, 1] he2,
      dualPoint (mkSpanPoint ![0, 1, 1] hu1), dualPoint (mkSpanPoint ![1, 0, 0] he0),
      dualPoint (mkSpanPoint ![1, 0, 1] hu3), ?_⟩
    simp only [mkSpanPoint_mem_dualPoint_iff]
    simp [dotProduct, Fin.sum_univ_three]

end JoinAndMeet

section Cardinalities

variable {K : Type*} [Field K] [Fintype K]

/-- The number of points of `PG(2, K)` is `|K|^2 + |K| + 1`. -/
theorem card_pgPoint :
    Fintype.card (PGPoint K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (pgPointEquivProjectivization K),
    Projectivization.card_of_finrank K (Fin 3 → K) (Module.finrank_fin_fun K)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.card_eq_fintype_card]
  ring

/-- The number of lines of `PG(2, K)` is `|K|^2 + |K| + 1`. -/
theorem card_pgLine :
    Fintype.card (PGLine K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  rw [Fintype.card_congr (dualEquiv K).symm, card_pgPoint]

/-- Points lying on a line `l` correspond bijectively to one-dimensional subspaces of `l.val`. -/
private noncomputable def pointsOnLineEquiv (l : PGLine K) :
    { p : PGPoint K // p ∈ l } ≃ Projectivization K l.val where
  toFun p :=
    Projectivization.mk'' (p.1.val.comap l.val.subtype) (by
      have hmap : (p.1.val.comap l.val.subtype).map l.val.subtype = p.1.val := by
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr p.2]
      have hfin := Submodule.finrank_map_subtype_eq l.val (p.1.val.comap l.val.subtype)
      rw [hmap, p.1.finrank_eq] at hfin
      exact hfin.symm)
  invFun x :=
    ⟨⟨x.submodule.map l.val.subtype, by
        rw [Submodule.finrank_map_subtype_eq]
        exact x.finrank_submodule⟩,
      Submodule.map_subtype_le l.val x.submodule⟩
  left_inv p := by
    apply Subtype.ext
    apply PGPoint.ext
    change ((Projectivization.mk'' _ _).submodule).map l.val.subtype = p.1.val
    rw [Projectivization.submodule_mk'', Submodule.map_comap_subtype, inf_eq_right.mpr p.2]
  right_inv x := by
    apply Projectivization.submodule_injective
    rw [Projectivization.submodule_mk'']
    exact Submodule.comap_map_eq_of_injective l.val.injective_subtype x.submodule

/-- Every line of `PG(2, K)` contains exactly `|K| + 1` points. -/
theorem card_points_on_line (l : PGLine K) :
    (Finset.univ.filter (fun p : PGPoint K ↦ p ∈ l)).card = Fintype.card K + 1 := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (pointsOnLineEquiv l),
    Projectivization.card_of_finrank_two K l.val l.finrank_eq, Nat.card_eq_fintype_card]

/-- Every point of `PG(2, K)` lies on exactly `|K| + 1` lines. -/
theorem card_lines_through_point (p : PGPoint K) :
    (Finset.univ.filter (fun l : PGLine K ↦ p ∈ l)).card = Fintype.card K + 1 := by
  have heq :
      (Finset.univ.filter (fun l : PGLine K ↦ p ∈ l)).card =
        (Finset.univ.filter (fun q : PGPoint K ↦ q ∈ dualPoint p)).card := by
    refine Finset.card_bij (fun l _ ↦ dualLine l) ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact dualLine_mem_dualPoint_iff.mpr hl
    · intro l₁ _ l₂ _ h
      have := congrArg dualPoint h
      simpa using this
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨dualPoint q, ?_, dualLine_dualPoint q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact dualLine_mem_dualPoint_iff.mp (by simpa using hq)
  rw [heq, card_points_on_line]

/-- The total number of point-line incidences in `PG(2, K)` is `(|K|^2 + |K| + 1) * (|K| + 1)`. -/
theorem card_pgIncidence :
    Fintype.card (PGIncidence K) =
      (Fintype.card K ^ 2 + Fintype.card K + 1) * (Fintype.card K + 1) := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun p l : _ ↦ p ∈ l))]
  simp only [Fintype.card_sigma, Fintype.card_subtype, card_lines_through_point,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, card_pgPoint]

end Cardinalities

section Arcs

variable {K : Type*} [Field K]

/-- A finite set of points in `PG(2, K)` is an arc if no three of its distinct points are
collinear. -/
def IsArc (S : Finset (PGPoint K)) : Prop :=
  ∀ ⦃p₁ p₂ p₃ : PGPoint K⦄, p₁ ∈ S → p₂ ∈ S → p₃ ∈ S →
    p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ∀ l : PGLine K, ¬ (p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l)

@[simp]
theorem isArc_iff {S : Finset (PGPoint K)} :
    IsArc S ↔
      ∀ ⦃p₁ p₂ p₃ : PGPoint K⦄, p₁ ∈ S → p₂ ∈ S → p₃ ∈ S →
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ∀ l : PGLine K, ¬ (p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l) :=
  Iff.rfl

/-- On an arc, two distinct pairs of points determine the same line if and only if they are the
same unordered pair. -/
theorem joinLine_eq_iff_pair_eq_of_isArc {S : Finset (PGPoint K)} (hS : IsArc S)
    {x y u v : PGPoint K} (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hxy : x ≠ y) (huv : u ≠ v) :
    joinLine hxy = joinLine huv ↔ ({x, y} : Finset (PGPoint K)) = {u, v} := by
  constructor
  · intro hL
    have hux : u = x ∨ u = y := by
      by_contra h
      push Not at h
      have hu_mem : u ∈ joinLine hxy := hL ▸ left_mem_joinLine huv
      exact hS hx hy hu hxy h.1.symm h.2.symm (joinLine hxy)
        ⟨left_mem_joinLine hxy, right_mem_joinLine hxy, hu_mem⟩
    have hvx : v = x ∨ v = y := by
      by_contra h
      push Not at h
      have hv_mem : v ∈ joinLine hxy := hL ▸ right_mem_joinLine huv
      exact hS hx hy hv hxy h.1.symm h.2.symm (joinLine hxy)
        ⟨left_mem_joinLine hxy, right_mem_joinLine hxy, hv_mem⟩
    rcases hux with rfl | rfl <;> rcases hvx with rfl | rfl
    · exact absurd rfl huv
    · rfl
    · exact Finset.pair_comm _ _
    · exact absurd rfl huv
  · intro hpair
    have hx_mem : x ∈ ({u, v} : Finset (PGPoint K)) := by
      rw [← hpair]
      simp
    have hy_mem : y ∈ ({u, v} : Finset (PGPoint K)) := by
      rw [← hpair]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
    rcases hx_mem with rfl | rfl <;> rcases hy_mem with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact joinLine_comm hxy
    · exact absurd rfl hxy

end Arcs

section FiniteFieldExistence

/-- Every prime power `q` is the cardinality of a finite field. -/
theorem exists_finite_field_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K), Fintype.card K = q := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_def (n := q)).mp hq
  have : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite _
  refine ⟨GaloisField p k, inferInstance, inferInstance, Classical.decEq _, ?_⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']

end FiniteFieldExistence

end Papers.arxiv_2608_27396
