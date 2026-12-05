module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koichi Inoue, "An alternative construction
   of the $G_2(2)$-graph", arXiv:2601.12235, https://arxiv.org/abs/2601.12235. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_12235/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Papers.arxiv_2601_12235.HyperovalPartition
public import Papers.arxiv_2601_12235.Preliminaries
public import Papers.arxiv_2601_12235.UnitarySpace

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FinCases

/-!
# The unitary symplectic graph $\Gamma$ on $36$ unit-norm vectors

This module formalizes Section 4 (Definition, `G2_2_graph_Construction.tex`, lines 135–137) of
`arXiv:2601.12235`: for any $3$-dimensional nondegenerate $\sigmaF4$-Hermitian space `(V, h)`, the
graph `unitarySymplecticGraph h` on `UnitaryVertex h` (`V₁`, cardinality `36`) joins distinct `u, v`
whenever `altForm h u.val v.val = 0`. We prove directly under standard Lean axioms that it is a
proper strongly regular graph with parameters `(36, 15, 6, 6)`
(`isProperSRGWith_unitarySymplecticGraph`).
-/

public section

namespace Papers.arxiv_2601_12235

open SimpleGraph

/-! ### Definition of `unitarySymplecticGraph` and isometric transport -/

/-- The unitary symplectic graph `Γ` on `UnitaryVertex h` (`V₁`), where distinct unit-norm
vectors `u ≠ v` are adjacent iff `altForm h u.val v.val = 0`. -/
def unitarySymplecticGraph {V : Type*} [AddCommGroup V] [Module F4 V]
    (h : V →ₛₗ[σF4] V →ₗ[F4] F4) : SimpleGraph (UnitaryVertex h) where
  Adj u v := u ≠ v ∧ altForm h u.val v.val = 0
  symm := ⟨fun _ _ ⟨hne, hs⟩ ↦ ⟨hne.symm, by rwa [altForm_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `unitarySymplecticGraph`. -/
theorem unitarySymplecticGraph_def {V : Type*} [AddCommGroup V] [Module F4 V]
    (h : V →ₛₗ[σF4] V →ₗ[F4] F4) :
    (unitarySymplecticGraph h).Adj = fun u v ↦ u ≠ v ∧ altForm h u.val v.val = 0 := by
  rfl

/-- Adjacency characterization for `unitarySymplecticGraph`. -/
@[simp]
theorem unitarySymplecticGraph_adj {V : Type*} [AddCommGroup V] [Module F4 V]
    (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (u v : UnitaryVertex h) :
    (unitarySymplecticGraph h).Adj u v ↔ u ≠ v ∧ altForm h u.val v.val = 0 := by
  rfl

noncomputable instance instDecidableRelUnitarySymplecticGraphAdj
    {V : Type*} [AddCommGroup V] [Module F4 V] (h : V →ₛₗ[σF4] V →ₗ[F4] F4) :
    DecidableRel (unitarySymplecticGraph h).Adj :=
  Classical.decRel _

/-- An isometric linear equivalence `(V, h₁) ≃ (W, h₂)` induces a graph isomorphism between
`unitarySymplecticGraph h₁` and `unitarySymplecticGraph h₂`. -/
noncomputable def unitarySymplecticGraph_iso_of_isometry
    {V W : Type*} [AddCommGroup V] [Module F4 V] [AddCommGroup W] [Module F4 W]
    {h₁ : V →ₛₗ[σF4] V →ₗ[F4] F4} {h₂ : W →ₛₗ[σF4] W →ₗ[F4] F4}
    (e : V ≃ₗ[F4] W) (he : ∀ x y, h₂ (e x) (e y) = h₁ x y) :
    unitarySymplecticGraph h₁ ≃g unitarySymplecticGraph h₂ where
  toFun x := ⟨e x.val, by rw [he, x.norm_eq_one]⟩
  invFun y := ⟨e.symm y.val, by
    simpa [← he (e.symm y.val) (e.symm y.val)] using y.norm_eq_one⟩
  left_inv x := UnitaryVertex.ext (e.symm_apply_apply x.val)
  right_inv y := UnitaryVertex.ext (e.apply_symm_apply y.val)
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, unitarySymplecticGraph_adj, ne_eq, UnitaryVertex.ext_iff,
      e.injective.eq_iff, altForm_apply, he]

/-- Pointwise action of `unitarySymplecticGraph_iso_of_isometry` on vertex coordinates. -/
@[simp]
theorem unitarySymplecticGraph_iso_of_isometry_apply
    {V W : Type*} [AddCommGroup V] [Module F4 V] [AddCommGroup W] [Module F4 W]
    {h₁ : V →ₛₗ[σF4] V →ₗ[F4] F4} {h₂ : W →ₛₗ[σF4] W →ₗ[F4] F4}
    (e : V ≃ₗ[F4] W) (he : ∀ x y, h₂ (e x) (e y) = h₁ x y) (x : UnitaryVertex h₁) :
    (unitarySymplecticGraph_iso_of_isometry e he x).val = e x.val := by
  rfl

/-! ### Symmetry and explicit SRG(36, 15, 6, 6) verification on the standard model -/

private noncomputable def u₀Std : UnitaryVertex stdHermForm :=
  ⟨![1, 0, 0], by simp [Fin.sum_univ_three]⟩

private lemma u₀Std_val_eq : u₀Std.val = ![1, 0, 0] := rfl

private lemma adj_u₀Std_iff (v : UnitaryVertex stdHermForm) :
    (unitarySymplecticGraph stdHermForm).Adj u₀Std v ↔
      v ≠ u₀Std ∧ (v.val 0 = 0 ∨ v.val 0 = 1) := by
  rw [unitarySymplecticGraph_adj, altForm_eq_zero_iff isSymm_stdHermForm]
  have hval : stdHermForm u₀Std.val v.val = v.val 0 := by
    rw [u₀Std_val_eq, stdHermForm_apply, Fin.sum_univ_three]
    simp
  rw [hval, ne_comm]

private lemma u₀_neighbor_cases {v : UnitaryVertex stdHermForm}
    (hv : (unitarySymplecticGraph stdHermForm).Adj u₀Std v) :
    (∃ c₁ c₂ : F4ˣ, v.val = ![1, (c₁ : F4), (c₂ : F4)]) ∨
      (∃ c : F4ˣ, v.val = ![0, (c : F4), 0]) ∨
      (∃ c : F4ˣ, v.val = ![0, 0, (c : F4)]) := by
  obtain ⟨hne, hv0⟩ := (adj_u₀Std_iff v).mp hv
  rcases (stdHermForm_self_eq_one_iff v.val).mp v.norm_eq_one with ⟨i, c, hi⟩ | hall
  · rcases hv0 with h0 | h0
    · fin_cases i
      · exfalso; have hci := congrFun hi 0; simp [h0] at hci; exact c.ne_zero hci.symm
      · exact Or.inr (Or.inl ⟨c, by ext k; fin_cases k <;> simp [hi]⟩)
      · exact Or.inr (Or.inr ⟨c, by ext k; fin_cases k <;> simp [hi]⟩)
    · fin_cases i
      · exfalso; apply hne; apply UnitaryVertex.ext
        have hci : (c : F4) = 1 := by simpa [h0] using (congrFun hi 0).symm
        ext k; fin_cases k <;> simp [hi, hci, u₀Std_val_eq]
      · exfalso; have := congrFun hi 0; simp [h0] at this
      · exfalso; have := congrFun hi 0; simp [h0] at this
  · rcases hv0 with h0 | h0
    · exact absurd h0 (hall 0)
    · exact Or.inl ⟨Units.mk0 (v.val 1) (hall 1), Units.mk0 (v.val 2) (hall 2), by
        ext k; fin_cases k <;> simp [h0]⟩

private lemma mkStd_1cc_norm (c₁ c₂ : F4ˣ) :
    stdHermForm ![1, (c₁ : F4), (c₂ : F4)] ![1, (c₁ : F4), (c₂ : F4)] = 1 :=
  (stdHermForm_self_eq_one_iff _).mpr (Or.inr fun i ↦ by
    fin_cases i <;> [exact one_ne_zero; exact c₁.ne_zero; exact c₂.ne_zero])

private lemma mkStd_0c0_norm (c : F4ˣ) :
    stdHermForm ![0, (c : F4), 0] ![0, (c : F4), 0] = 1 :=
  (stdHermForm_self_eq_one_iff _).mpr (Or.inl ⟨1, c, by ext k; fin_cases k <;> simp⟩)

private lemma mkStd_00c_norm (c : F4ˣ) :
    stdHermForm ![0, 0, (c : F4)] ![0, 0, (c : F4)] = 1 :=
  (stdHermForm_self_eq_one_iff _).mpr (Or.inl ⟨2, c, by ext k; fin_cases k <;> simp⟩)

private lemma card_neighborSet_u₀Std :
    Fintype.card ((unitarySymplecticGraph stdHermForm).neighborSet u₀Std) = 15 := by
  classical
  let _ : Fintype F4ˣ := Fintype.ofFinite F4ˣ
  let e : (unitarySymplecticGraph stdHermForm).neighborSet u₀Std ≃
      (F4ˣ × F4ˣ) ⊕ (F4ˣ ⊕ F4ˣ) :=
    { toFun := fun v ↦
        if h0 : v.1.val 0 = 1 then
          if h12 : v.1.val 1 ≠ 0 ∧ v.1.val 2 ≠ 0 then
            Sum.inl (Units.mk0 (v.1.val 1) h12.1, Units.mk0 (v.1.val 2) h12.2)
          else Sum.inl (1, 1)
        else if h1 : v.1.val 1 ≠ 0 then Sum.inr (Sum.inl (Units.mk0 (v.1.val 1) h1))
        else if h2 : v.1.val 2 ≠ 0 then Sum.inr (Sum.inr (Units.mk0 (v.1.val 2) h2))
        else Sum.inl (1, 1)
      invFun := Sum.elim
        (fun p ↦ ⟨⟨![1, (p.1 : F4), (p.2 : F4)], mkStd_1cc_norm p.1 p.2⟩, by
          rw [SimpleGraph.mem_neighborSet, adj_u₀Std_iff]
          refine ⟨fun h ↦ p.1.ne_zero ?_, Or.inr rfl⟩
          simpa [u₀Std_val_eq] using congrFun (congrArg UnitaryVertex.val h) 1⟩)
        (Sum.elim
          (fun c ↦ ⟨⟨![0, (c : F4), 0], mkStd_0c0_norm c⟩, by
            rw [SimpleGraph.mem_neighborSet, adj_u₀Std_iff]
            refine ⟨fun h ↦ (one_ne_zero : (1 : F4) ≠ 0) ?_, Or.inl rfl⟩
            simpa [u₀Std_val_eq] using (congrFun (congrArg UnitaryVertex.val h) 0).symm⟩)
          (fun c ↦ ⟨⟨![0, 0, (c : F4)], mkStd_00c_norm c⟩, by
            rw [SimpleGraph.mem_neighborSet, adj_u₀Std_iff]
            refine ⟨fun h ↦ (one_ne_zero : (1 : F4) ≠ 0) ?_, Or.inl rfl⟩
            simpa [u₀Std_val_eq] using (congrFun (congrArg UnitaryVertex.val h) 0).symm⟩))
      left_inv := fun v ↦ by
        ext1; apply UnitaryVertex.ext
        rcases u₀_neighbor_cases v.2 with ⟨c₁, c₂, hv⟩ | ⟨c, hv⟩ | ⟨c, hv⟩
        · simp [hv, c₁.ne_zero, c₂.ne_zero]
        · simp [hv, c.ne_zero, zero_ne_one]
        · simp [hv, c.ne_zero, zero_ne_one]
      right_inv := by
        rintro (⟨c₁, c₂⟩ | c | c)
        · simp [c₁.ne_zero, c₂.ne_zero]
        · simp [c.ne_zero, zero_ne_one]
        · simp [c.ne_zero, zero_ne_one] }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, card_F4_units]

private noncomputable def diagAut (d : Fin 3 → F4ˣ) :
    unitarySymplecticGraph stdHermForm ≃g unitarySymplecticGraph stdHermForm :=
  unitarySymplecticGraph_iso_of_isometry
    { toFun := fun x i ↦ (d i : F4) * x i
      invFun := fun y i ↦ ((d i)⁻¹ : F4ˣ) * y i
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [smul_eq_mul]; ring }
    fun x y ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, stdHermForm_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]
      calc σF4 (d i : F4) * σF4 (x i) * ((d i : F4) * y i)
          = (σF4 (d i : F4) * (d i : F4)) * (σF4 (x i) * y i) := by ring
        _ = σF4 (x i) * y i := by rw [σF4_mul_self_eq_one (d i).ne_zero, one_mul]

private lemma diagAut_u₀Std (d : Fin 3 → F4ˣ) (hd0 : d 0 = 1) :
    diagAut d u₀Std = u₀Std := by
  apply UnitaryVertex.ext; ext i
  fin_cases i <;> simp [diagAut, unitarySymplecticGraph_iso_of_isometry, u₀Std_val_eq, hd0]

private noncomputable def swap12Aut :
    unitarySymplecticGraph stdHermForm ≃g unitarySymplecticGraph stdHermForm :=
  unitarySymplecticGraph_iso_of_isometry
    { toFun := fun x ↦ ![x 0, x 2, x 1]
      invFun := fun x ↦ ![x 0, x 2, x 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [smul_eq_mul] }
    fun x y ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, stdHermForm_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
      ring

private lemma swap12Aut_u₀Std : swap12Aut u₀Std = u₀Std := by
  apply UnitaryVertex.ext; ext i
  fin_cases i <;> simp [swap12Aut, unitarySymplecticGraph_iso_of_isometry, u₀Std_val_eq]

private noncomputable def frobAut :
    unitarySymplecticGraph stdHermForm ≃g unitarySymplecticGraph stdHermForm where
  toFun x := ⟨fun i ↦ σF4 (x.val i), by
    have hnorm := congrArg σF4 x.norm_eq_one
    rw [stdHermForm_apply, map_sum, map_one] at hnorm
    rw [stdHermForm_apply, ← hnorm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, σF4_involutive]⟩
  invFun x := ⟨fun i ↦ σF4 (x.val i), by
    have hnorm := congrArg σF4 x.norm_eq_one
    rw [stdHermForm_apply, map_sum, map_one] at hnorm
    rw [stdHermForm_apply, ← hnorm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, σF4_involutive]⟩
  left_inv x := UnitaryVertex.ext (funext fun i ↦ σF4_involutive (x.val i))
  right_inv x := UnitaryVertex.ext (funext fun i ↦ σF4_involutive (x.val i))
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, unitarySymplecticGraph_adj, ne_eq, UnitaryVertex.ext_iff]
    have hinj : (fun i ↦ σF4 (x.val i)) = (fun i ↦ σF4 (y.val i)) ↔ x.val = y.val :=
      ⟨fun h ↦ funext fun i ↦ σF4.injective (congrFun h i), fun h ↦ by rw [h]⟩
    have hform : stdHermForm (fun i ↦ σF4 (x.val i)) (fun i ↦ σF4 (y.val i)) =
        σF4 (stdHermForm x.val y.val) := by
      simp only [stdHermForm_apply, map_sum, map_mul]
    have hform2 : stdHermForm (fun i ↦ σF4 (y.val i)) (fun i ↦ σF4 (x.val i)) =
        σF4 (stdHermForm y.val x.val) := by
      simp only [stdHermForm_apply, map_sum, map_mul]
    have halt : altForm stdHermForm (fun i ↦ σF4 (x.val i)) (fun i ↦ σF4 (y.val i)) =
        σF4 (altForm stdHermForm x.val y.val) := by
      rw [altForm_apply, altForm_apply, map_add, hform, hform2]
    rw [hinj, halt, map_eq_zero]

private lemma frobAut_u₀Std : frobAut u₀Std = u₀Std := by
  apply UnitaryVertex.ext; ext i; fin_cases i <;> simp [frobAut, u₀Std_val_eq]

private noncomputable def vAStd : UnitaryVertex stdHermForm := ⟨![1, 1, 1], mkStd_1cc_norm 1 1⟩
private noncomputable def vBStd : UnitaryVertex stdHermForm := ⟨![0, 1, 0], mkStd_0c0_norm 1⟩
private noncomputable def vCStd : UnitaryVertex stdHermForm :=
  ⟨![ωF4, 0, 0], (stdHermForm_self_eq_one_iff _).mpr
    (Or.inl ⟨0, Units.mk0 ωF4 ωF4_ne_zero, by ext k; fin_cases k <;> simp⟩)⟩
private noncomputable def vDStd : UnitaryVertex stdHermForm :=
  ⟨![ωF4, 1, 1], (stdHermForm_self_eq_one_iff _).mpr (Or.inr fun i ↦ by
    fin_cases i <;> [exact ωF4_ne_zero; exact one_ne_zero; exact one_ne_zero])⟩

private lemma exists_stab_u₀Std_adj {v : UnitaryVertex stdHermForm}
    (hv : (unitarySymplecticGraph stdHermForm).Adj u₀Std v) :
    ∃ φ : unitarySymplecticGraph stdHermForm ≃g unitarySymplecticGraph stdHermForm,
      φ u₀Std = u₀Std ∧ (φ v = vAStd ∨ φ v = vBStd) := by
  rcases u₀_neighbor_cases hv with ⟨c₁, c₂, hval⟩ | ⟨c, hval⟩ | ⟨c, hval⟩
  · refine ⟨diagAut ![1, c₁⁻¹, c₂⁻¹], diagAut_u₀Std _ rfl, Or.inl ?_⟩
    apply UnitaryVertex.ext; ext i; fin_cases i <;>
      simp [diagAut, unitarySymplecticGraph_iso_of_isometry, hval, vAStd]
  · refine ⟨diagAut ![1, c⁻¹, 1], diagAut_u₀Std _ rfl, Or.inr ?_⟩
    apply UnitaryVertex.ext; ext i; fin_cases i <;>
      simp [diagAut, unitarySymplecticGraph_iso_of_isometry, hval, vBStd]
  · refine ⟨swap12Aut.trans (diagAut ![1, c⁻¹, 1]), ?_, Or.inr ?_⟩
    · simp only [RelIso.trans_apply, swap12Aut_u₀Std, diagAut_u₀Std ![1, c⁻¹, 1] rfl]
    · apply UnitaryVertex.ext; ext i; fin_cases i <;>
        simp [RelIso.trans_apply, swap12Aut, diagAut, unitarySymplecticGraph_iso_of_isometry,
          hval, vBStd]

private lemma exists_stab_u₀Std_nonAdj {v : UnitaryVertex stdHermForm}
    (hne : v ≠ u₀Std) (hnadj : ¬ (unitarySymplecticGraph stdHermForm).Adj u₀Std v) :
    ∃ φ : unitarySymplecticGraph stdHermForm ≃g unitarySymplecticGraph stdHermForm,
      φ u₀Std = u₀Std ∧ (φ v = vCStd ∨ φ v = vDStd) := by
  have hv0 : v.val 0 = ωF4 ∨ v.val 0 = ωF4 + 1 := by
    rcases mem_F4_cases (v.val 0) with h | h | h | h
    · exact (hnadj ((adj_u₀Std_iff v).mpr ⟨hne, Or.inl h⟩)).elim
    · exact (hnadj ((adj_u₀Std_iff v).mpr ⟨hne, Or.inr h⟩)).elim
    · exact Or.inl h
    · exact Or.inr h
  have hnorm_w : ∀ w : UnitaryVertex stdHermForm, w.val 0 = ωF4 →
      (w.val 1 = 0 ∧ w.val 2 = 0) ∨ (w.val 1 ≠ 0 ∧ w.val 2 ≠ 0) := fun w hw0 ↦ by
    have hs := w.norm_eq_one
    rw [stdHermForm_diag, hw0, pow_three_eq_one_F4 ωF4_ne_zero] at hs
    by_cases h1 : w.val 1 = 0 <;> by_cases h2 : w.val 2 = 0
    · exact Or.inl ⟨h1, h2⟩
    · exfalso; rw [h1, zero_pow (by decide), add_zero, pow_three_eq_one_F4 h2,
        add_self_F4] at hs; exact zero_ne_one hs
    · exfalso; rw [h2, zero_pow (by decide), add_zero, pow_three_eq_one_F4 h1,
        add_self_F4] at hs; exact zero_ne_one hs
    · exact Or.inr ⟨h1, h2⟩
  have finish : ∀ (ψ : unitarySymplecticGraph stdHermForm ≃g unitarySymplecticGraph stdHermForm),
      ψ u₀Std = u₀Std → (ψ v).val 0 = ωF4 →
      ∃ φ : unitarySymplecticGraph stdHermForm ≃g unitarySymplecticGraph stdHermForm,
        φ u₀Std = u₀Std ∧ (φ v = vCStd ∨ φ v = vDStd) := by
    intro ψ hψu hψ0
    rcases hnorm_w (ψ v) hψ0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨ψ, hψu, Or.inl (UnitaryVertex.ext (funext fun i ↦ by
        fin_cases i <;> simp [vCStd, hψ0, h1, h2]))⟩
    · let c₁ := Units.mk0 ((ψ v).val 1) h1
      let c₂ := Units.mk0 ((ψ v).val 2) h2
      refine ⟨ψ.trans (diagAut ![1, c₁⁻¹, c₂⁻¹]), ?_, Or.inr ?_⟩
      · simp only [RelIso.trans_apply, hψu, diagAut_u₀Std ![1, c₁⁻¹, c₂⁻¹] rfl]
      · apply UnitaryVertex.ext; ext i; fin_cases i <;>
          simp [RelIso.trans_apply, diagAut, unitarySymplecticGraph_iso_of_isometry,
            vDStd, hψ0, c₁, c₂, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2]
  rcases hv0 with hv0 | hv0
  · exact finish (RelIso.refl _) rfl hv0
  · exact finish frobAut frobAut_u₀Std (by simp [frobAut, hv0, σF4_ωF4_add_one])

private lemma commonNeighbors_u₀Std_iff (v w : UnitaryVertex stdHermForm) :
    w ∈ (unitarySymplecticGraph stdHermForm).commonNeighbors u₀Std v ↔
      w ∈ (unitarySymplecticGraph stdHermForm).neighborSet u₀Std ∧
        w ≠ v ∧ (stdHermForm v.val w.val = 0 ∨ stdHermForm v.val w.val = 1) := by
  simp only [SimpleGraph.mem_commonNeighbors, SimpleGraph.mem_neighborSet,
    unitarySymplecticGraph_adj, altForm_eq_zero_iff isSymm_stdHermForm, ne_comm]

private lemma F4_nonunit_sums :
    (ωF4 + ωF4 = 0) ∧ ((ωF4 + 1) + (ωF4 + 1) = 0) ∧ (ωF4 + (ωF4 + 1) = 1) ∧
    (1 + ωF4 ≠ 0 ∧ 1 + ωF4 ≠ 1) ∧ (1 + (ωF4 + 1) ≠ 0 ∧ 1 + (ωF4 + 1) ≠ 1) ∧
    ((ωF4 + 1) + 1 ≠ 0 ∧ (ωF4 + 1) + 1 ≠ 1) ∧
    ((ωF4 + 1) + (1 + ωF4) = 0) ∧ ((ωF4 + 1) + (1 + (ωF4 + 1)) = 1) ∧
    ((ωF4 + 1) + (ωF4 + ωF4) ≠ 0 ∧ (ωF4 + 1) + (ωF4 + ωF4) ≠ 1) ∧
    ((ωF4 + 1) + (ωF4 + (ωF4 + 1)) ≠ 0 ∧ (ωF4 + 1) + (ωF4 + (ωF4 + 1)) ≠ 1) ∧
    ((ωF4 + 1) + ((ωF4 + 1) + (ωF4 + 1)) ≠ 0 ∧ (ωF4 + 1) + ((ωF4 + 1) + (ωF4 + 1)) ≠ 1) := by
  obtain ⟨h01, h0w, h0w1, h1w, h1w1, hww1⟩ := F4_four_distinct
  have h1 : (ωF4 + 1) + 1 = ωF4 := by rw [add_assoc, add_self_F4, add_zero]
  have h2 : 1 + ωF4 = ωF4 + 1 := add_comm 1 ωF4
  have h3 : 1 + (ωF4 + 1) = ωF4 := by rw [add_comm 1 (ωF4 + 1), h1]
  have h4 : ωF4 + (ωF4 + 1) = 1 := by rw [← add_assoc, add_self_F4, zero_add]
  refine ⟨add_self_F4 ωF4, add_self_F4 _, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2]; exact ⟨h0w1.symm, h1w1.symm⟩
  · rw [h3]; exact ⟨h0w.symm, h1w.symm⟩
  · rw [h1]; exact ⟨h0w.symm, h1w.symm⟩
  · rw [h2, add_self_F4]
  · rw [h3, add_comm (ωF4 + 1) ωF4, h4]
  · rw [add_self_F4, add_zero]; exact ⟨h0w1.symm, h1w1.symm⟩
  · rw [h4, add_comm (ωF4 + 1) 1, h3]; exact ⟨h0w.symm, h1w.symm⟩
  · rw [add_self_F4, add_zero]; exact ⟨h0w1.symm, h1w1.symm⟩

private lemma card_commonNeighbors_vAStd :
    Fintype.card ((unitarySymplecticGraph stdHermForm).commonNeighbors u₀Std vAStd) = 6 := by
  classical
  let wA : Fin 6 → UnitaryVertex stdHermForm
    | 0 => ⟨![1, ωF4, ωF4], mkStd_1cc_norm (Units.mk0 ωF4 ωF4_ne_zero) (Units.mk0 ωF4 ωF4_ne_zero)⟩
    | 1 => ⟨![1, ωF4 + 1, ωF4 + 1], mkStd_1cc_norm
        (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)
        (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)⟩
    | 2 => ⟨![1, ωF4, ωF4 + 1], mkStd_1cc_norm
        (Units.mk0 ωF4 ωF4_ne_zero) (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)⟩
    | 3 => ⟨![1, ωF4 + 1, ωF4], mkStd_1cc_norm
        (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm) (Units.mk0 ωF4 ωF4_ne_zero)⟩
    | 4 => ⟨![0, 1, 0], mkStd_0c0_norm 1⟩
    | 5 => ⟨![0, 0, 1], mkStd_00c_norm 1⟩
  have hwA_mem : ∀ k, wA k ∈ (unitarySymplecticGraph stdHermForm).commonNeighbors u₀Std vAStd := by
    intro k; rw [commonNeighbors_u₀Std_iff, SimpleGraph.mem_neighborSet, adj_u₀Std_iff]
    obtain ⟨h01, h0w, h0w1, h1w, h1w1, hww1⟩ := F4_four_distinct
    have h4 : ωF4 + (ωF4 + 1) = 1 := F4_nonunit_sums.2.2.1
    have h4' : (ωF4 + 1) + ωF4 = 1 := add_comm ωF4 (ωF4 + 1) ▸ h4
    have hne_u0 : ∀ {x : UnitaryVertex stdHermForm},
        (x.val 0 ≠ 1 ∨ x.val 1 ≠ 0 ∨ x.val 2 ≠ 0) → x ≠ u₀Std := by
      intro x hx heq
      have h0 := congrFun (congrArg UnitaryVertex.val heq) 0
      have h1 := congrFun (congrArg UnitaryVertex.val heq) 1
      have h2 := congrFun (congrArg UnitaryVertex.val heq) 2
      rcases hx with h | h | h <;> apply h <;> simp [h0, h1, h2, u₀Std_val_eq]
    have hne_vA : ∀ {x : UnitaryVertex stdHermForm},
        (x.val 0 ≠ 1 ∨ x.val 1 ≠ 1 ∨ x.val 2 ≠ 1) → x ≠ vAStd := by
      intro x hx heq
      have h0 := congrFun (congrArg UnitaryVertex.val heq) 0
      have h1 := congrFun (congrArg UnitaryVertex.val heq) 1
      have h2 := congrFun (congrArg UnitaryVertex.val heq) 2
      rcases hx with h | h | h <;> apply h <;> simp [h0, h1, h2, vAStd]
    have h3 : (3 : F4) = 1 := by
      calc (3 : F4) = 2 + 1 := by norm_num
        _ = 1 := by rw [two_eq_zero_F4, zero_add]
    fin_cases k
    · refine ⟨⟨hne_u0 (Or.inr (Or.inl (by simp [wA, h0w.symm]))), Or.inr rfl⟩,
        hne_vA (Or.inr (Or.inl (by simp [wA, h1w.symm]))),
        Or.inr (by dsimp [wA, vAStd]; rw [stdHermForm_fin3]; simp; ring_nf; simp [two_eq_zero_F4])⟩
    · refine ⟨⟨hne_u0 (Or.inr (Or.inl (by simp [wA, h0w1.symm]))), Or.inr rfl⟩,
        hne_vA (Or.inr (Or.inl (by simp [wA, h1w1.symm]))),
        Or.inr (by
          dsimp [wA, vAStd]
          rw [stdHermForm_fin3]
          simp only [map_one, one_mul]
          ring_nf
          simp [two_eq_zero_F4, h3])⟩
    · refine ⟨⟨hne_u0 (Or.inr (Or.inl (by simp [wA, h0w.symm]))), Or.inr rfl⟩,
        hne_vA (Or.inr (Or.inl (by simp [wA, h1w.symm]))),
        Or.inl (by dsimp [wA, vAStd]; rw [stdHermForm_fin3]; simp; ring_nf; simp [two_eq_zero_F4])⟩
    · refine ⟨⟨hne_u0 (Or.inr (Or.inl (by simp [wA, h0w1.symm]))), Or.inr rfl⟩,
        hne_vA (Or.inr (Or.inl (by simp [wA, h1w1.symm]))),
        Or.inl (by dsimp [wA, vAStd]; rw [stdHermForm_fin3]; simp; ring_nf; simp [two_eq_zero_F4])⟩
    · refine ⟨⟨hne_u0 (Or.inl (by simp [wA, h01])), Or.inl rfl⟩,
        hne_vA (Or.inl (by simp [wA, h01])),
        Or.inr (by simp [wA, vAStd, Fin.sum_univ_three])⟩
    · refine ⟨⟨hne_u0 (Or.inl (by simp [wA, h01])), Or.inl rfl⟩,
        hne_vA (Or.inl (by simp [wA, h01])),
        Or.inr (by simp [wA, vAStd, Fin.sum_univ_three])⟩
  have hwA_inj : Function.Injective wA := by
    intro a b hab
    obtain ⟨h01, h0w, h0w1, h1w, h1w1, hww1⟩ := F4_four_distinct
    have h1 := congrFun (congrArg UnitaryVertex.val hab) 1
    have h2 := congrFun (congrArg UnitaryVertex.val hab) 2
    fin_cases a <;> fin_cases b <;> simp_all [wA]
  let idx : UnitaryVertex stdHermForm → Fin 6 := fun w ↦
    if w.val 0 = 0 then if w.val 1 ≠ 0 then 4 else 5
    else if w.val 1 = ωF4 then if w.val 2 = ωF4 then 0 else 2
    else if w.val 2 = ωF4 then 3 else 1
  have e : (unitarySymplecticGraph stdHermForm).commonNeighbors u₀Std vAStd ≃ Fin 6 :=
    { toFun := fun w ↦ idx w.1
      invFun := fun k ↦ ⟨wA k, hwA_mem k⟩
      left_inv := fun w ↦ by
        ext1
        have hw := (commonNeighbors_u₀Std_iff vAStd w.1).mp w.2
        rcases u₀_neighbor_cases hw.1 with ⟨c₁, c₂, hval⟩ | ⟨c, hval⟩ | ⟨c, hval⟩
        · have hv := hw.2.2; rw [hval, vAStd, stdHermForm_fin3] at hv
          simp only [map_one, one_mul, add_assoc] at hv
          obtain ⟨h01, h0w, h0w1, h1w, h1w1, hww1⟩ := F4_four_distinct
          have h12 : (1 : F4) + ((c₁ : F4) + (c₂ : F4)) = 0 ∨
              (1 : F4) + ((c₁ : F4) + (c₂ : F4)) = 1 := hv
          rcases mem_F4_cases (c₁ : F4) with hc1 | hc1 | hc1 | hc1 <;>
            rcases mem_F4_cases (c₂ : F4) with hc2 | hc2 | hc2 | hc2
          all_goals try exact (c₁.ne_zero hc1).elim
          all_goals try exact (c₂.ne_zero hc2).elim
          · exfalso; apply hw.2.1; apply UnitaryVertex.ext; ext k
            fin_cases k <;> simp [hval, hc1, hc2, vAStd]
          · exfalso; rw [hc1, hc2, ← add_assoc, add_self_F4, zero_add] at h12
            rcases h12 with h | h <;> [exact h0w.symm h; exact h1w.symm h]
          · exfalso; rw [hc1, hc2, ← add_assoc, add_self_F4, zero_add] at h12
            rcases h12 with h | h <;> [exact h0w1.symm h; exact h1w1.symm h]
          · exfalso; rw [hc1, hc2, add_comm ωF4 1, ← add_assoc, add_self_F4, zero_add] at h12
            rcases h12 with h | h <;> [exact h0w.symm h; exact h1w.symm h]
          · apply UnitaryVertex.ext; ext k
            fin_cases k <;> simp [idx, wA, hval, hc1, hc2, h01.symm]
          · apply UnitaryVertex.ext; ext k
            fin_cases k <;> simp [idx, wA, hval, hc1, hc2, h01.symm, hww1.symm]
          · exfalso; rw [hc1, hc2, add_comm (ωF4 + 1) 1, ← add_assoc, add_self_F4, zero_add] at h12
            rcases h12 with h | h <;> [exact h0w1.symm h; exact h1w1.symm h]
          · apply UnitaryVertex.ext; ext k
            fin_cases k <;> simp [idx, wA, hval, hc1, hc2, h01.symm]
          · apply UnitaryVertex.ext; ext k
            fin_cases k <;> simp [idx, wA, hval, hc1, hc2, h01.symm, hww1.symm]
        · have hv := hw.2.2; rw [hval, vAStd, stdHermForm_fin3] at hv
          simp only [map_one, one_mul, mul_zero, zero_add, add_zero] at hv
          rcases hv with h | h
          · exact (c.ne_zero h).elim
          · apply UnitaryVertex.ext; ext k; fin_cases k <;> simp [idx, wA, hval, h]
        · have hv := hw.2.2; rw [hval, vAStd, stdHermForm_fin3] at hv
          simp only [map_one, one_mul, mul_zero, zero_add, add_zero] at hv
          rcases hv with h | h
          · exact (c.ne_zero h).elim
          · apply UnitaryVertex.ext; ext k; fin_cases k <;> simp [idx, wA, hval, h]
      right_inv := fun k ↦ by
        obtain ⟨h01, h0w, h0w1, h1w, h1w1, hww1⟩ := F4_four_distinct
        fin_cases k <;> simp [idx, wA, h01.symm, hww1.symm] }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma card_commonNeighbors_vBStd :
    Fintype.card ((unitarySymplecticGraph stdHermForm).commonNeighbors u₀Std vBStd) = 6 := by
  classical
  let _ : Fintype F4ˣ := Fintype.ofFinite F4ˣ
  let e : (unitarySymplecticGraph stdHermForm).commonNeighbors u₀Std vBStd ≃ F4ˣ ⊕ F4ˣ :=
    { toFun := fun w ↦
        if h0 : w.1.val 0 = 1 then
          if h2 : w.1.val 2 ≠ 0 then Sum.inl (Units.mk0 (w.1.val 2) h2) else Sum.inl 1
        else if h2 : w.1.val 2 ≠ 0 then Sum.inr (Units.mk0 (w.1.val 2) h2) else Sum.inr 1
      invFun := Sum.elim
        (fun c ↦ ⟨⟨![1, 1, (c : F4)], mkStd_1cc_norm 1 c⟩, by
          rw [commonNeighbors_u₀Std_iff, SimpleGraph.mem_neighborSet, adj_u₀Std_iff]
          refine ⟨⟨fun h ↦ c.ne_zero (by
            simpa [u₀Std_val_eq] using congrFun (congrArg UnitaryVertex.val h) 2), Or.inr rfl⟩,
            fun h ↦ (one_ne_zero : (1 : F4) ≠ 0) (by
              simpa [vBStd] using congrFun (congrArg UnitaryVertex.val h) 0),
            Or.inr (by simp [vBStd, Fin.sum_univ_three])⟩⟩)
        (fun c ↦ ⟨⟨![0, 0, (c : F4)], mkStd_00c_norm c⟩, by
          rw [commonNeighbors_u₀Std_iff, SimpleGraph.mem_neighborSet, adj_u₀Std_iff]
          refine ⟨⟨fun h ↦ (one_ne_zero : (1 : F4) ≠ 0) (by
            simpa [u₀Std_val_eq] using (congrFun (congrArg UnitaryVertex.val h) 0).symm),
            Or.inl rfl⟩, fun h ↦ (one_ne_zero : (1 : F4) ≠ 0) (by
              simpa [vBStd] using (congrFun (congrArg UnitaryVertex.val h) 1).symm),
            Or.inl (by simp [vBStd, Fin.sum_univ_three])⟩⟩)
      left_inv := fun w ↦ by
        ext1
        have hw := (commonNeighbors_u₀Std_iff vBStd w.1).mp w.2
        rcases u₀_neighbor_cases hw.1 with ⟨c₁, c₂, hval⟩ | ⟨c, hval⟩ | ⟨c, hval⟩
        · have hv := hw.2.2; rw [hval, vBStd, stdHermForm_fin3] at hv
          simp only [map_zero, zero_mul, map_one, one_mul, zero_add, add_zero] at hv
          rcases hv with h | h
          · exact (c₁.ne_zero h).elim
          · apply UnitaryVertex.ext; ext k; fin_cases k <;> simp [hval, h, c₂.ne_zero]
        · have hv := hw.2.2; rw [hval, vBStd, stdHermForm_fin3] at hv
          simp only [map_zero, zero_mul, map_one, one_mul, zero_add, add_zero] at hv
          rcases hv with h | h
          · exact (c.ne_zero h).elim
          · exfalso; apply hw.2.1; apply UnitaryVertex.ext; ext k
            fin_cases k <;> simp [hval, h, vBStd]
        · apply UnitaryVertex.ext; ext k; fin_cases k <;> simp [hval, c.ne_zero, zero_ne_one]
      right_inv := by rintro (c | c) <;> simp [c.ne_zero, zero_ne_one] }
  rw [Fintype.card_congr e, Fintype.card_sum, card_F4_units]

private lemma card_commonNeighbors_vCStd :
    Fintype.card ((unitarySymplecticGraph stdHermForm).commonNeighbors u₀Std vCStd) = 6 := by
  classical
  let _ : Fintype F4ˣ := Fintype.ofFinite F4ˣ
  let e : (unitarySymplecticGraph stdHermForm).commonNeighbors u₀Std vCStd ≃ F4ˣ ⊕ F4ˣ :=
    { toFun := fun w ↦
        if h1 : w.1.val 1 ≠ 0 then Sum.inl (Units.mk0 (w.1.val 1) h1)
        else if h2 : w.1.val 2 ≠ 0 then Sum.inr (Units.mk0 (w.1.val 2) h2)
        else Sum.inl 1
      invFun := Sum.elim
        (fun c ↦ ⟨⟨![0, (c : F4), 0], mkStd_0c0_norm c⟩, by
          rw [commonNeighbors_u₀Std_iff, SimpleGraph.mem_neighborSet, adj_u₀Std_iff]
          refine ⟨⟨fun h ↦ (one_ne_zero : (1 : F4) ≠ 0) (by
            simpa [u₀Std_val_eq] using (congrFun (congrArg UnitaryVertex.val h) 0).symm),
            Or.inl rfl⟩, fun h ↦ ωF4_ne_zero (by
              simpa [vCStd] using (congrFun (congrArg UnitaryVertex.val h) 0).symm),
            Or.inl (by simp [vCStd, Fin.sum_univ_three])⟩⟩)
        (fun c ↦ ⟨⟨![0, 0, (c : F4)], mkStd_00c_norm c⟩, by
          rw [commonNeighbors_u₀Std_iff, SimpleGraph.mem_neighborSet, adj_u₀Std_iff]
          refine ⟨⟨fun h ↦ (one_ne_zero : (1 : F4) ≠ 0) (by
            simpa [u₀Std_val_eq] using (congrFun (congrArg UnitaryVertex.val h) 0).symm),
            Or.inl rfl⟩, fun h ↦ ωF4_ne_zero (by
              simpa [vCStd] using (congrFun (congrArg UnitaryVertex.val h) 0).symm),
            Or.inl (by simp [vCStd, Fin.sum_univ_three])⟩⟩)
      left_inv := fun w ↦ by
        ext1
        have hw := (commonNeighbors_u₀Std_iff vCStd w.1).mp w.2
        rcases u₀_neighbor_cases hw.1 with ⟨c₁, c₂, hval⟩ | ⟨c, hval⟩ | ⟨c, hval⟩
        · have hv := hw.2.2; rw [hval, vCStd, stdHermForm_fin3] at hv
          simp only [σF4_ωF4, mul_one, map_zero, zero_mul, add_zero] at hv
          obtain ⟨_, _, h0w1, _, h1w1, _⟩ := F4_four_distinct
          rcases hv with h | h
          · exact (h0w1 h.symm).elim
          · exact (h1w1 h.symm).elim
        · apply UnitaryVertex.ext; ext k; fin_cases k <;> simp [hval, c.ne_zero]
        · apply UnitaryVertex.ext; ext k; fin_cases k <;> simp [hval, c.ne_zero]
      right_inv := by rintro (c | c) <;> simp [c.ne_zero] }
  rw [Fintype.card_congr e, Fintype.card_sum, card_F4_units]

private lemma card_commonNeighbors_vDStd :
    Fintype.card ((unitarySymplecticGraph stdHermForm).commonNeighbors u₀Std vDStd) = 6 := by
  classical
  let wD : Fin 6 → UnitaryVertex stdHermForm
    | 0 => ⟨![1, 1, ωF4], mkStd_1cc_norm 1 (Units.mk0 ωF4 ωF4_ne_zero)⟩
    | 1 => ⟨![1, ωF4, 1], mkStd_1cc_norm (Units.mk0 ωF4 ωF4_ne_zero) 1⟩
    | 2 => ⟨![1, 1, ωF4 + 1], mkStd_1cc_norm 1 (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)⟩
    | 3 => ⟨![1, ωF4 + 1, 1], mkStd_1cc_norm (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm) 1⟩
    | 4 => ⟨![0, 1, 0], mkStd_0c0_norm 1⟩
    | 5 => ⟨![0, 0, 1], mkStd_00c_norm 1⟩
  have hwD_mem : ∀ k, wD k ∈ (unitarySymplecticGraph stdHermForm).commonNeighbors u₀Std vDStd := by
    intro k; rw [commonNeighbors_u₀Std_iff, SimpleGraph.mem_neighborSet, adj_u₀Std_iff]
    obtain ⟨h01, h0w, h0w1, h1w, h1w1, hww1⟩ := F4_four_distinct
    have hne_u0 : ∀ {x : UnitaryVertex stdHermForm},
        (x.val 0 ≠ 1 ∨ x.val 1 ≠ 0 ∨ x.val 2 ≠ 0) → x ≠ u₀Std := by
      intro x hx heq
      have h0 := congrFun (congrArg UnitaryVertex.val heq) 0
      have h1 := congrFun (congrArg UnitaryVertex.val heq) 1
      have h2 := congrFun (congrArg UnitaryVertex.val heq) 2
      rcases hx with h | h | h <;> apply h <;> simp [h0, h1, h2, u₀Std_val_eq]
    have hne_vD : ∀ {x : UnitaryVertex stdHermForm}, x.val 0 ≠ ωF4 → x ≠ vDStd := by
      intro x hx heq
      exact hx (by simpa [vDStd] using congrFun (congrArg UnitaryVertex.val heq) 0)
    have h3 : (3 : F4) = 1 := by
      calc (3 : F4) = 2 + 1 := by norm_num
        _ = 1 := by rw [two_eq_zero_F4, zero_add]
    fin_cases k
    · refine ⟨⟨hne_u0 (Or.inr (Or.inl (by simp [wD, h01.symm]))), Or.inr rfl⟩,
        hne_vD (by simp [wD, h1w]),
        Or.inl (by
          dsimp [wD, vDStd]
          rw [stdHermForm_fin3, σF4_ωF4, map_one]
          ring_nf
          simp [two_eq_zero_F4])⟩
    · refine ⟨⟨hne_u0 (Or.inr (Or.inl (by simp [wD, h0w.symm]))), Or.inr rfl⟩,
        hne_vD (by simp [wD, h1w]),
        Or.inl (by
          dsimp [wD, vDStd]
          rw [stdHermForm_fin3, σF4_ωF4, map_one]
          ring_nf
          simp [two_eq_zero_F4])⟩
    · refine ⟨⟨hne_u0 (Or.inr (Or.inl (by simp [wD, h01.symm]))), Or.inr rfl⟩,
        hne_vD (by simp [wD, h1w]),
        Or.inr (by
          dsimp [wD, vDStd]
          rw [stdHermForm_fin3, σF4_ωF4, map_one]
          ring_nf
          simp [two_eq_zero_F4, h3])⟩
    · refine ⟨⟨hne_u0 (Or.inr (Or.inl (by simp [wD, h0w1.symm]))), Or.inr rfl⟩,
        hne_vD (by simp [wD, h1w]),
        Or.inr (by
          dsimp [wD, vDStd]
          rw [stdHermForm_fin3, σF4_ωF4, map_one]
          ring_nf
          simp [two_eq_zero_F4, h3])⟩
    · refine ⟨⟨hne_u0 (Or.inl (by simp [wD, h01])), Or.inl rfl⟩,
        hne_vD (by simp [wD, h0w]),
        Or.inr (by simp [wD, vDStd, Fin.sum_univ_three])⟩
    · refine ⟨⟨hne_u0 (Or.inl (by simp [wD, h01])), Or.inl rfl⟩,
        hne_vD (by simp [wD, h0w]),
        Or.inr (by simp [wD, vDStd, Fin.sum_univ_three])⟩
  let idx : UnitaryVertex stdHermForm → Fin 6 := fun w ↦
    if w.val 0 = 0 then if w.val 1 ≠ 0 then 4 else 5
    else if w.val 2 = ωF4 then 0
    else if w.val 1 = ωF4 then 1
    else if w.val 2 = ωF4 + 1 then 2 else 3
  have e : (unitarySymplecticGraph stdHermForm).commonNeighbors u₀Std vDStd ≃ Fin 6 :=
    { toFun := fun w ↦ idx w.1
      invFun := fun k ↦ ⟨wD k, hwD_mem k⟩
      left_inv := fun w ↦ by
        ext1
        have hw := (commonNeighbors_u₀Std_iff vDStd w.1).mp w.2
        rcases u₀_neighbor_cases hw.1 with ⟨c₁, c₂, hval⟩ | ⟨c, hval⟩ | ⟨c, hval⟩
        · have hv := hw.2.2; rw [hval, vDStd, stdHermForm_fin3] at hv
          simp only [σF4_ωF4, mul_one, map_one, one_mul] at hv
          obtain ⟨h01, h0w, h0w1, h1w, h1w1, hww1⟩ := F4_four_distinct
          have hnw : ¬ (ωF4 = 0 ∨ ωF4 = 1) := by simp [h0w.symm, h1w.symm]
          have hnw1 : ¬ (ωF4 + 1 = 0 ∨ ωF4 + 1 = 1) := by simp [h0w1.symm, h1w1.symm]
          rcases mem_F4_cases (c₁ : F4) with hc1 | hc1 | hc1 | hc1 <;>
            rcases mem_F4_cases (c₂ : F4) with hc2 | hc2 | hc2 | hc2
          all_goals try exact (c₁.ne_zero hc1).elim
          all_goals try exact (c₂.ne_zero hc2).elim
          · exfalso; rw [hc1, hc2, add_assoc (ωF4 + 1), add_self_F4, add_zero] at hv
            exact hnw1 hv
          · apply UnitaryVertex.ext; ext k
            fin_cases k <;> simp [idx, wD, hval, hc1, hc2, h01.symm]
          · apply UnitaryVertex.ext; ext k
            fin_cases k <;> simp [idx, wD, hval, hc1, hc2, h01.symm, h1w, hww1.symm]
          · apply UnitaryVertex.ext; ext k
            fin_cases k <;> simp [idx, wD, hval, hc1, hc2, h01.symm, h1w]
          · exfalso; rw [hc1, hc2, add_assoc (ωF4 + 1), add_self_F4, add_zero] at hv
            exact hnw1 hv
          · exfalso
            have hs : ωF4 + 1 + ωF4 + (ωF4 + 1) = ωF4 := by
              calc ωF4 + 1 + ωF4 + (ωF4 + 1)
                  = (ωF4 + 1 + (ωF4 + 1)) + ωF4 := by ring
                _ = ωF4 := by rw [add_self_F4, zero_add]
            rw [hc1, hc2, hs] at hv; exact hnw hv
          · apply UnitaryVertex.ext; ext k
            fin_cases k <;> simp [idx, wD, hval, hc1, hc2, h01.symm, h0w.symm, h1w, hww1.symm]
          · exfalso; rw [hc1, hc2, add_self_F4, zero_add] at hv
            exact hnw hv
          · exfalso; rw [hc1, hc2, add_self_F4, zero_add] at hv
            exact hnw1 hv
        · have hv := hw.2.2; rw [hval, vDStd, stdHermForm_fin3] at hv
          simp only [map_one, one_mul, mul_zero, zero_add, add_zero] at hv
          rcases hv with h | h
          · exact (c.ne_zero h).elim
          · apply UnitaryVertex.ext; ext k; fin_cases k <;> simp [idx, wD, hval, h]
        · have hv := hw.2.2; rw [hval, vDStd, stdHermForm_fin3] at hv
          simp only [map_one, one_mul, mul_zero, zero_add, add_zero] at hv
          rcases hv with h | h
          · exact (c.ne_zero h).elim
          · apply UnitaryVertex.ext; ext k; fin_cases k <;> simp [idx, wD, hval, h]
      right_inv := fun k ↦ by
        obtain ⟨h01, h0w, h0w1, h1w, h1w1, hww1⟩ := F4_four_distinct
        fin_cases k <;> simp [idx, wD, h01.symm, h1w, h1w1, hww1.symm] }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma card_neighborSet_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G ≃g G) (u : V) :
    Fintype.card (G.neighborSet (φ u)) = Fintype.card (G.neighborSet u) :=
  Fintype.card_congr
    { toFun := fun q ↦ ⟨φ.symm q.1, by
        have hq := q.2
        rw [SimpleGraph.mem_neighborSet] at hq ⊢
        simpa using (φ.symm.map_rel_iff).mpr hq⟩
      invFun := fun q ↦ ⟨φ q.1, by
        have hq := q.2
        rw [SimpleGraph.mem_neighborSet] at hq ⊢
        exact (φ.map_rel_iff).mpr hq⟩
      left_inv := fun q ↦ Subtype.ext (φ.apply_symm_apply _)
      right_inv := fun q ↦ Subtype.ext (φ.symm_apply_apply _) }

private lemma card_commonNeighbors_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G ≃g G) (u v : V) :
    Fintype.card (G.commonNeighbors (φ u) (φ v)) = Fintype.card (G.commonNeighbors u v) :=
  Fintype.card_congr
    { toFun := fun r ↦ ⟨φ.symm r.1, by
        have hr := r.2
        rw [SimpleGraph.mem_commonNeighbors] at hr ⊢
        exact ⟨by simpa using (φ.symm.map_rel_iff).mpr hr.1,
          by simpa using (φ.symm.map_rel_iff).mpr hr.2⟩⟩
      invFun := fun r ↦ ⟨φ r.1, by
        have hr := r.2
        rw [SimpleGraph.mem_commonNeighbors] at hr ⊢
        exact ⟨(φ.map_rel_iff).mpr hr.1, (φ.map_rel_iff).mpr hr.2⟩⟩
      left_inv := fun r ↦ Subtype.ext (φ.apply_symm_apply _)
      right_inv := fun r ↦ Subtype.ext (φ.symm_apply_apply _) }

private lemma exists_iso_to_u₀Std (u : UnitaryVertex stdHermForm) :
    ∃ φ : unitarySymplecticGraph stdHermForm ≃g unitarySymplecticGraph stdHermForm,
      φ u = u₀Std := by
  obtain ⟨b, hb0, hb_ortho, hb_norm⟩ := exists_orthonormal_basis_with_first
    isSymm_stdHermForm nondegenerate_stdHermForm (by simp) u.norm_eq_one
  refine ⟨unitarySymplecticGraph_iso_of_isometry b.equivFun
    (hermitian_equiv_fin3_of_orthonormal_basis hb_ortho hb_norm), ?_⟩
  apply UnitaryVertex.ext
  change b.equivFun u.val = u₀Std.val
  rw [← hb0, basis_equivFun_self]
  ext i; fin_cases i <;> simp [u₀Std_val_eq]

private lemma isProperSRGWith_unitarySymplecticGraph_std :
    IsProperSRGWith (unitarySymplecticGraph stdHermForm) 36 15 6 6 := by
  rw [isProperSRGWith_iff]
  refine ⟨⟨card_unitaryVertex isSymm_stdHermForm nondegenerate_stdHermForm (by simp), ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · intro u
    obtain ⟨φ, hφ⟩ := exists_iso_to_u₀Std u
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← card_neighborSet_iso φ u, hφ,
      card_neighborSet_u₀Std]
  · intro u v huv
    obtain ⟨φ₁, hφ₁⟩ := exists_iso_to_u₀Std u
    have hadj₁ : (unitarySymplecticGraph stdHermForm).Adj u₀Std (φ₁ v) := by
      rw [← hφ₁]; exact φ₁.map_rel_iff.mpr huv
    obtain ⟨φ₂, hφ₂u, hφ₂v⟩ := exists_stab_u₀Std_adj hadj₁
    let φ := φ₁.trans φ₂
    rw [← card_commonNeighbors_iso φ u v, show φ u = u₀Std by simp [φ, hφ₁, hφ₂u]]
    rcases hφ₂v with h | h <;> rw [show φ v = _ from h]
    · exact card_commonNeighbors_vAStd
    · exact card_commonNeighbors_vBStd
  · intro u v hne hnadj
    obtain ⟨φ₁, hφ₁⟩ := exists_iso_to_u₀Std u
    have hne₁ : φ₁ v ≠ u₀Std := by rw [← hφ₁]; exact φ₁.injective.ne hne.symm
    have hnadj₁ : ¬ (unitarySymplecticGraph stdHermForm).Adj u₀Std (φ₁ v) := by
      rw [← hφ₁]; exact fun h ↦ hnadj (φ₁.map_rel_iff.mp h)
    obtain ⟨φ₂, hφ₂u, hφ₂v⟩ := exists_stab_u₀Std_nonAdj hne₁ hnadj₁
    let φ := φ₁.trans φ₂
    rw [← card_commonNeighbors_iso φ u v, show φ u = u₀Std by simp [φ, hφ₁, hφ₂u]]
    rcases hφ₂v with h | h <;> rw [show φ v = _ from h]
    · exact card_commonNeighbors_vCStd
    · exact card_commonNeighbors_vDStd
  · intro htop
    have hadj : (unitarySymplecticGraph stdHermForm).Adj u₀Std vCStd := by
      rw [htop]; intro heq
      have h0 := congrFun (congrArg UnitaryVertex.val heq) 0
      exact ωF4_ne_one (by simpa [u₀Std_val_eq, vCStd] using h0.symm)
    have h0 := ((adj_u₀Std_iff vCStd).mp hadj).2
    obtain ⟨_, _, _, h1w, _, _⟩ := F4_four_distinct
    rcases h0 with h | h
    · exact ωF4_ne_zero h
    · exact h1w h.symm
  · intro hbot
    have hadj : (unitarySymplecticGraph stdHermForm).Adj u₀Std vBStd := by
      rw [adj_u₀Std_iff]
      exact ⟨fun h ↦ (one_ne_zero : (1 : F4) ≠ 0) (by simpa [u₀Std_val_eq, vBStd] using
        (congrFun (congrArg UnitaryVertex.val h) 0).symm), Or.inl rfl⟩
    rw [hbot] at hadj; exact hadj

/-- For any $3$-dimensional nondegenerate `σF4`-Hermitian space `(V, h)`,
`unitarySymplecticGraph h` is a proper strongly regular graph with parameters `(36, 15, 6, 6)`. -/
theorem isProperSRGWith_unitarySymplecticGraph {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3) :
    IsProperSRGWith (unitarySymplecticGraph h) 36 15 6 6 := by
  obtain ⟨e, he⟩ := exists_hermitian_equiv_fin3 hh hnd hdim
  exact (IsProperSRGWith.iso_iff (unitarySymplecticGraph_iso_of_isometry e he)).mpr
    isProperSRGWith_unitarySymplecticGraph_std

end Papers.arxiv_2601_12235
