module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import Papers.arxiv_2607_16890.BinaryFieldExamples

/-!
# $\mathbb{F}_{64}$ Counterexample for Subspace Reduction Along Generic Bases

Formalization of the explicit $\mathbb{F}_{64} / \mathbb{F}_8 / \mathbb{F}_2$ counterexample
showing that reducing a $4$-dimensional $\mathbb{F}_2$-subspace along an arbitrary
$\mathbb{F}_2$-basis of $\mathbb{F}_8$ (whose elementwise inverses fail to span $\mathbb{F}_8$)
need not yield an $\mathbb{F}_8$-linear subspace, from Example 2 of Ermes Franch, Chunlei Li, and
Angelica Piccirillo, *"Decoding Desarguesian spread codes beyond half minimum distance"*
(`arXiv:2607.16890v1`).

## Main declarations

* `f64_reduction_not_subfieldLinear`, `galoisField_2_6_reduction_not_subfieldLinear`.

## Source correspondence

* `Decoding.tex`:
  * Example 2 (lines 269–275): `f64_reduction_not_subfieldLinear`,
    `galoisField_2_6_reduction_not_subfieldLinear`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### $\mathbb{F}_{64}$ counterexample for generic bases -/

section F64Example

open Polynomial

private lemma f64_lin {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}
    (hα : α ^ 6 + α + 1 = 0) (c0 c1 c2 c3 c4 c5 : ZMod 2)
    (h : c0 • (1 : E) + c1 • α + c2 • α ^ 2 + c3 • α ^ 3 + c4 • α ^ 4 + c5 • α ^ 5 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 := by
  have haeval : Polynomial.aeval α (X ^ 6 + X + 1 : Polynomial (ZMod 2)) = 0 := by
    simpa [map_add, map_pow] using hα
  have hli := linearIndependent_pow_of_irreducible_aeval_eq_zero irreducible_X6_add_X_add_one haeval
  have hdeg : (X ^ 6 + X + 1 : Polynomial (ZMod 2)).natDegree = 6 := by compute_degree!
  let g : Fin 6 → ZMod 2 := ![c0, c1, c2, c3, c4, c5]
  let f : Fin (X ^ 6 + X + 1 : Polynomial (ZMod 2)).natDegree → ZMod 2 := g ∘ finCongr hdeg
  have hsum : ∑ i, f i • α ^ (i : ℕ) = 0 := by
    have h0 : ∑ i : Fin 6, g i • α ^ (i : ℕ) = 0 := by
      simpa [g, Fin.sum_univ_six, add_assoc] using h
    rw [← h0]
    exact Fintype.sum_equiv (finCongr hdeg) _ _ fun i ↦ rfl
  have hall := Fintype.linearIndependent_iff.mp hli f hsum
  exact ⟨by simpa [f, g] using hall ((finCongr hdeg).symm 0),
    by simpa [f, g] using hall ((finCongr hdeg).symm 1),
    by simpa [f, g] using hall ((finCongr hdeg).symm 2),
    by simpa [f, g] using hall ((finCongr hdeg).symm 3),
    by simpa [f, g] using hall ((finCongr hdeg).symm 4),
    by simpa [f, g] using hall ((finCongr hdeg).symm 5)⟩

private lemma f64_subfield_props {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}
    (hα : α ^ 6 + α + 1 = 0) :
    let b₁ : E := α + α ^ 2 + α ^ 3
    let b₂ : E := α ^ 3 + α ^ 4
    let K : IntermediateField (ZMod 2) E := IntermediateField.adjoin (ZMod 2) {b₁, b₂}
    K.toSubmodule = Submodule.span (ZMod 2) {1, b₁, b₂} ∧
      Module.finrank (ZMod 2) K = 3 ∧ FiniteDimensional (ZMod 2) K := by
  intro b₁ b₂ K
  have h2 : (2 : E) = 0 := two_eq_zero_of_algebra_zmod2
  have hb1_sq : b₁ ^ 2 = 1 + b₁ + b₂ := by
    dsimp only [b₁, b₂]
    linear_combination hα + (α ^ 5 + α ^ 4 - α - 1) * h2
  have hb12 : b₁ * b₂ = b₁ + b₂ := by
    dsimp only [b₁, b₂]
    linear_combination α * hα + (α ^ 6 + α ^ 5 - α ^ 3 - α ^ 2 - α) * h2
  have hb2_sq : b₂ ^ 2 = 1 + b₁ := by
    dsimp only [b₁, b₂]
    linear_combination (α ^ 2 + 1) * hα + (α ^ 7 - α ^ 3 - α ^ 2 - α - 1) * h2
  have hb1_inv : b₁⁻¹ = b₁ + b₂ := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination hb1_sq + hb12 + (b₁ + b₂) * h2
  have hb2_inv : b₂⁻¹ = 1 + b₁ + b₂ := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination hb12 + hb2_sq + (b₁ + b₂) * h2
  have hmemK0 : ∀ x : E, x ∈ Submodule.span (ZMod 2) {1, b₁, b₂} ↔
      ∃ a b c : ZMod 2, a • (1 : E) + b • b₁ + c • b₂ = x := by
    intro x
    have hset : ({1, b₁, b₂} : Set E) = Set.range ![1, b₁, b₂] := by
      ext y; simp; tauto
    rw [hset, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨f 0, f 1, f 2, by simp [Fin.sum_univ_three, add_assoc]⟩
    · rintro ⟨a, b, c, rfl⟩; exact ⟨![a, b, c], by simp [Fin.sum_univ_three, add_assoc]⟩
  let K0 : IntermediateField (ZMod 2) E :=
    { carrier := Submodule.span (ZMod 2) {1, b₁, b₂}
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      one_mem' := Submodule.subset_span (by simp)
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
      mul_mem' := fun {x y} hx hy ↦ by
        rw [SetLike.mem_coe, hmemK0] at hx hy ⊢
        rcases hx with ⟨a, b, c, rfl⟩
        rcases hy with ⟨d, e, f, rfl⟩
        refine ⟨a * d + b * e + c * f,
          a * e + b * d + b * e + b * f + c * e + c * f,
          a * f + c * d + b * e + b * f + c * e, ?_⟩
        simp only [Algebra.smul_def, map_add, map_mul]
        linear_combination -(algebraMap (ZMod 2) E b * algebraMap (ZMod 2) E e) * hb1_sq -
          (algebraMap (ZMod 2) E b * algebraMap (ZMod 2) E f +
            algebraMap (ZMod 2) E c * algebraMap (ZMod 2) E e) * hb12 -
          (algebraMap (ZMod 2) E c * algebraMap (ZMod 2) E f) * hb2_sq
      inv_mem' := fun {x} hx ↦ by
        rw [SetLike.mem_coe, hmemK0] at hx ⊢
        rcases hx with ⟨a, b, c, rfl⟩
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one c with rfl | rfl
        · exact ⟨0, 0, 0, by simp⟩
        · exact ⟨1, 1, 1, by simp [hb2_inv, add_assoc]⟩
        · exact ⟨0, 1, 1, by simp [hb1_inv]⟩
        · refine ⟨0, 1, 0, ?_⟩
          have h : (b₁ + b₂)⁻¹ = b₁ := inv_eq_of_mul_eq_one_right (by
            linear_combination hb1_sq + hb12 + (b₁ + b₂) * h2)
          simpa using h.symm
        · exact ⟨1, 0, 0, by simp⟩
        · refine ⟨1, 1, 0, ?_⟩
          have h : (1 + b₂)⁻¹ = 1 + b₁ := inv_eq_of_mul_eq_one_right (by
            linear_combination hb12 + (b₁ + b₂) * h2)
          simpa using h.symm
        · refine ⟨1, 0, 1, ?_⟩
          have h : (1 + b₁)⁻¹ = 1 + b₂ := inv_eq_of_mul_eq_one_right (by
            linear_combination hb12 + (b₁ + b₂) * h2)
          simpa using h.symm
        · refine ⟨0, 0, 1, ?_⟩
          have h : (1 + b₁ + b₂)⁻¹ = b₂ := inv_eq_of_mul_eq_one_right (by
            linear_combination hb12 + hb2_sq + (b₁ + b₂) * h2)
          simpa [add_assoc] using h.symm }
  have hK_eq : K = K0 := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) ?_
    · rintro x (rfl | rfl) <;> exact Submodule.subset_span (by simp)
    · intro x hx
      rcases (hmemK0 x).mp hx with ⟨a, b, c, rfl⟩
      have h1K : b₁ ∈ K := IntermediateField.subset_adjoin (ZMod 2) {b₁, b₂} (by simp)
      have h2K : b₂ ∈ K := IntermediateField.subset_adjoin (ZMod 2) {b₁, b₂} (by simp)
      exact K.add_mem
        (K.add_mem (K.toSubmodule.smul_mem a K.one_mem) (K.toSubmodule.smul_mem b h1K))
        (K.toSubmodule.smul_mem c h2K)
  have hK_sub : K.toSubmodule = Submodule.span (ZMod 2) {1, b₁, b₂} := by
    rw [hK_eq]; rfl
  have hli_b : LinearIndependent (ZMod 2) ![1, b₁, b₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • (1 : E) + c 1 • α + c 1 • α ^ 2 + (c 1 + c 2) • α ^ 3 +
        c 2 • α ^ 4 + (0 : ZMod 2) • α ^ 5 = 0 := by
      have hsmul : ∀ x : ZMod 2, ∀ y : E, x • y = algebraMap (ZMod 2) E x * y := fun _ _ ↦
        Algebra.smul_def _ _
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, b₁, b₂, hsmul, map_add,
        map_zero, zero_mul, add_zero] at hc ⊢
      linear_combination hc
    obtain ⟨h0', h1', _, _, h4', _⟩ := f64_lin hα _ _ _ _ _ _ h0
    intro i
    match i with
    | 0 => exact h0'
    | 1 => exact h1'
    | 2 => exact h4'
  have hK_dim : Module.finrank (ZMod 2) K = 3 := by
    have h1 : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) K.toSubmodule := rfl
    rw [h1, hK_sub, show ({1, b₁, b₂} : Set E) = Set.range ![1, b₁, b₂] by
      ext x; simp; tauto, finrank_span_eq_card hli_b, Fintype.card_fin]
  have hK_fin : FiniteDimensional (ZMod 2) K := by
    rw [show K = K0 from hK_eq]
    exact Module.finite_of_finrank_pos (by rw [← hK_eq, hK_dim]; decide)
  exact ⟨hK_sub, hK_dim, hK_fin⟩

private lemma f64_reduceSubspace_props {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}
    (hα : α ^ 6 + α + 1 = 0) :
    let b₁ : E := α + α ^ 2 + α ^ 3
    let b₂ : E := α ^ 3 + α ^ 4
    let V : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {1, α ^ 3, α ^ 4, α ^ 5}
    reduceSubspace (ZMod 2) V ![1, b₁, b₂] = Submodule.span (ZMod 2) {1 + α ^ 3, 1 + α ^ 4} ∧
      Module.finrank (ZMod 2) (reduceSubspace (ZMod 2) V ![1, b₁, b₂]) = 2 := by
  intro b₁ b₂ V
  have h2 : (2 : E) = 0 := two_eq_zero_of_algebra_zmod2
  have hb1_sq : b₁ ^ 2 = 1 + b₁ + b₂ := by
    dsimp only [b₁, b₂]
    linear_combination hα + (α ^ 5 + α ^ 4 - α - 1) * h2
  have hb12 : b₁ * b₂ = b₁ + b₂ := by
    dsimp only [b₁, b₂]
    linear_combination α * hα + (α ^ 6 + α ^ 5 - α ^ 3 - α ^ 2 - α) * h2
  have hb2_sq : b₂ ^ 2 = 1 + b₁ := by
    dsimp only [b₁, b₂]
    linear_combination (α ^ 2 + 1) * hα + (α ^ 7 - α ^ 3 - α ^ 2 - α - 1) * h2
  have hb1_inv : b₁⁻¹ = b₁ + b₂ := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination hb1_sq + hb12 + (b₁ + b₂) * h2
  have hb2_inv : b₂⁻¹ = 1 + b₁ + b₂ := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination hb12 + hb2_sq + (b₁ + b₂) * h2
  have hb1_ne : b₁ ≠ 0 := fun h ↦ by
    have := (f64_lin hα 0 1 1 1 0 0 (by simpa [b₁] using h)).2.1; exact one_ne_zero this
  have hb2_ne : b₂ ≠ 0 := fun h ↦ by
    have := (f64_lin hα 0 0 0 1 1 0 (by simpa [b₂] using h)).2.2.2.1; exact one_ne_zero this
  have hmemV : ∀ x : E, x ∈ V ↔
      ∃ c0 c3 c4 c5 : ZMod 2, c0 • (1 : E) + c3 • α ^ 3 + c4 • α ^ 4 + c5 • α ^ 5 = x := by
    intro x
    have hset : ({1, α ^ 3, α ^ 4, α ^ 5} : Set E) = Set.range ![1, α ^ 3, α ^ 4, α ^ 5] := by
      ext y; simp; tauto
    rw [show V = Submodule.span (ZMod 2) {1, α ^ 3, α ^ 4, α ^ 5} from rfl, hset,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨f 0, f 1, f 2, f 3, by simp [Fin.sum_univ_four, add_assoc]⟩
    · rintro ⟨a, b, c, d, rfl⟩; exact ⟨![a, b, c, d], by simp [Fin.sum_univ_four, add_assoc]⟩
  have hv1 : (1 : E) ∈ V := Submodule.subset_span (by simp)
  have hv3 : α ^ 3 ∈ V := Submodule.subset_span (by simp)
  have hv4 : α ^ 4 ∈ V := Submodule.subset_span (by simp)
  have hv5 : α ^ 5 ∈ V := Submodule.subset_span (by simp)
  have hred_eq : reduceSubspace (ZMod 2) V ![1, b₁, b₂] =
      Submodule.span (ZMod 2) {1 + α ^ 3, 1 + α ^ 4} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro z hz
      rw [mem_reduceSubspace_iff] at hz
      have hz0 : z ∈ V := by simpa using hz 0
      have hz1 : b₁⁻¹ * z ∈ V := (mem_scaledSubspace_iff_inv_mul hb1_ne).mp (by simpa using hz 1)
      rcases (hmemV z).mp hz0 with ⟨c0, c3, c4, c5, rfl⟩
      rcases (hmemV _).mp hz1 with ⟨d0, d3, d4, d5, hd⟩
      have hb1_inv_α : b₁⁻¹ = α + α ^ 2 + α ^ 4 := by
        rw [hb1_inv]; dsimp only [b₁, b₂]; linear_combination α ^ 3 * h2
      have hα6 : α ^ 6 = α + 1 := by linear_combination hα - (α + 1) * h2
      have hα7 : α ^ 7 = α ^ 2 + α := by rw [pow_succ, hα6]; ring
      have hα8 : α ^ 8 = α ^ 3 + α ^ 2 := by rw [pow_succ, hα7]; ring
      have hα9 : α ^ 9 = α ^ 4 + α ^ 3 := by rw [pow_succ, hα8]; ring
      let A0 := algebraMap (ZMod 2) E c0
      let A3 := algebraMap (ZMod 2) E c3
      let A4 := algebraMap (ZMod 2) E c4
      let A5 := algebraMap (ZMod 2) E c5
      let D0 := algebraMap (ZMod 2) E d0
      let D3 := algebraMap (ZMod 2) E d3
      let D4 := algebraMap (ZMod 2) E d4
      let D5 := algebraMap (ZMod 2) E d5
      have heq : (c4 + c5 + d0) • (1 : E) + (c0 + c3 + c4) • α + (c0 + c3 + c4 + c5) • α ^ 2 +
          (c4 + c5 + d3) • α ^ 3 + (c0 + c3 + c5 + d4) • α ^ 4 +
          (c3 + c4 + d5) • α ^ 5 = 0 := by
        have hsmul : ∀ x : ZMod 2, ∀ y : E, x • y = algebraMap (ZMod 2) E x * y := fun _ _ ↦
          Algebra.smul_def _ _
        simp only [hsmul, map_add, hb1_inv_α] at hd ⊢
        change (A4 + A5 + D0) * 1 + (A0 + A3 + A4) * α + (A0 + A3 + A4 + A5) * α ^ 2 +
          (A4 + A5 + D3) * α ^ 3 + (A0 + A3 + A5 + D4) * α ^ 4 + (A3 + A4 + D5) * α ^ 5 = 0
        have hd' : A0 * (α + α ^ 2 + α ^ 4) + A3 * (α ^ 4 + α ^ 5 + α ^ 7) +
            A4 * (α ^ 5 + α ^ 6 + α ^ 8) + A5 * (α ^ 6 + α ^ 7 + α ^ 9) =
            D0 * 1 + D3 * α ^ 3 + D4 * α ^ 4 + D5 * α ^ 5 := by
          change D0 * 1 + D3 * α ^ 3 + D4 * α ^ 4 + D5 * α ^ 5 =
            (α + α ^ 2 + α ^ 4) * (A0 * 1 + A3 * α ^ 3 + A4 * α ^ 4 + A5 * α ^ 5) at hd
          linear_combination -hd
        rw [hα6, hα7, hα8, hα9] at hd'
        linear_combination hd' + (D0 + D3 * α ^ 3 + D4 * α ^ 4 + D5 * α ^ 5 - A5 * α) * h2
      obtain ⟨_, hcα, hcα2, _, _, _⟩ := f64_lin hα _ _ _ _ _ _ heq
      have hc5 : c5 = 0 := by rw [hcα, zero_add] at hcα2; exact hcα2
      have hc0 : c0 = c3 + c4 := zmod2_eq_add_of_add_add_eq_zero hcα
      rw [hc5, hc0, zero_smul, add_zero, Submodule.mem_span_pair]
      refine ⟨c3, c4, ?_⟩
      simp only [Algebra.smul_def, map_add]; ring
    · rintro x (rfl | rfl)
      · rw [SetLike.mem_coe, mem_reduceSubspace_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
          Fin.forall_fin_one]
        refine ⟨?_, ?_, ?_⟩
        · change (1 + α ^ 3) ∈ scaledSubspace (ZMod 2) 1 V
          rw [scaledSubspace_one]
          exact V.add_mem hv1 hv3
        · change (1 + α ^ 3) ∈ scaledSubspace (ZMod 2) b₁ V
          rw [mem_scaledSubspace_iff_inv_mul hb1_ne]
          have hcalc : b₁⁻¹ * (1 + α ^ 3) = α ^ 5 := by
            rw [hb1_inv]; dsimp only [b₁, b₂]
            linear_combination α * hα + (α ^ 6 + α ^ 4 + α ^ 3) * h2
          rw [hcalc]; exact hv5
        · change (1 + α ^ 3) ∈ scaledSubspace (ZMod 2) b₂ V
          rw [mem_scaledSubspace_iff_inv_mul hb2_ne]
          have hcalc : b₂⁻¹ * (1 + α ^ 3) = 1 + α ^ 3 + α ^ 5 := by
            rw [hb2_inv]; dsimp only [b₁, b₂]
            linear_combination α * hα + (α ^ 6 + α ^ 4 + α ^ 3) * h2
          rw [hcalc]; exact V.add_mem (V.add_mem hv1 hv3) hv5
      · rw [SetLike.mem_coe, mem_reduceSubspace_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
          Fin.forall_fin_one]
        refine ⟨?_, ?_, ?_⟩
        · change (1 + α ^ 4) ∈ scaledSubspace (ZMod 2) 1 V
          rw [scaledSubspace_one]
          exact V.add_mem hv1 hv4
        · change (1 + α ^ 4) ∈ scaledSubspace (ZMod 2) b₁ V
          rw [mem_scaledSubspace_iff_inv_mul hb1_ne]
          have hcalc : b₁⁻¹ * (1 + α ^ 4) = 1 + α ^ 3 + α ^ 4 + α ^ 5 := by
            rw [hb1_inv]; dsimp only [b₁, b₂]
            linear_combination (1 + α ^ 2) * hα + (α ^ 7 - 1) * h2
          rw [hcalc]; exact V.add_mem (V.add_mem (V.add_mem hv1 hv3) hv4) hv5
        · change (1 + α ^ 4) ∈ scaledSubspace (ZMod 2) b₂ V
          rw [mem_scaledSubspace_iff_inv_mul hb2_ne]
          have hcalc : b₂⁻¹ * (1 + α ^ 4) = α ^ 3 + α ^ 5 := by
            rw [hb2_inv]; dsimp only [b₁, b₂]
            linear_combination (1 + α ^ 2) * hα + (α ^ 7 + α ^ 4) * h2
          rw [hcalc]; exact V.add_mem hv3 hv5
  have hli_red : LinearIndependent (ZMod 2) ![1 + α ^ 3, 1 + α ^ 4] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : (c 0 + c 1) • (1 : E) + (0 : ZMod 2) • α + (0 : ZMod 2) • α ^ 2 +
        c 0 • α ^ 3 + c 1 • α ^ 4 + (0 : ZMod 2) • α ^ 5 = 0 := by
      have hsmul : ∀ x : ZMod 2, ∀ y : E, x • y = algebraMap (ZMod 2) E x * y := fun _ _ ↦
        Algebra.smul_def _ _
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hsmul, map_add, map_zero, zero_mul, add_zero] at hc ⊢
      linear_combination hc
    obtain ⟨_, _, _, hc0, hc1, _⟩ := f64_lin hα _ _ _ _ _ _ h0
    intro i
    match i with
    | 0 => exact hc0
    | 1 => exact hc1
  have hred_dim : Module.finrank (ZMod 2) (reduceSubspace (ZMod 2) V ![1, b₁, b₂]) = 2 := by
    have hset : ({1 + α ^ 3, 1 + α ^ 4} : Set E) = Set.range ![1 + α ^ 3, 1 + α ^ 4] := by
      ext x; simp; tauto
    rw [hred_eq, hset, finrank_span_eq_card hli_red, Fintype.card_fin]
  exact ⟨hred_eq, hred_dim⟩

/-- Over any extension $E / \mathbb{F}_2$ containing a root $\alpha$ of $X^6 + X + 1$, the
elements $b_1 = \alpha + \alpha^2 + \alpha^3$ and $b_2 = \alpha^3 + \alpha^4$ generate a
degree-$3$ intermediate field $K = \mathrm{span}_{\mathbb{F}_2}\{1, b_1, b_2\}$, and for
$V = \mathrm{span}_{\mathbb{F}_2}\{1, \alpha^3, \alpha^4, \alpha^5\}$ the reduction
$f_{\mathrm{red}}(V, (1, b_1, b_2))$ equals $\mathrm{span}_{\mathbb{F}_2}
\{1 + \alpha^3, 1 + \alpha^4\}$ of $\mathbb{F}_2$-dimension $2$, which cannot be any $K$-linear
subspace. -/
theorem f64_reduction_not_subfieldLinear {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}
    (hα : α ^ 6 + α + 1 = 0) :
    let b₁ : E := α + α ^ 2 + α ^ 3
    let b₂ : E := α ^ 3 + α ^ 4
    let K : IntermediateField (ZMod 2) E := IntermediateField.adjoin (ZMod 2) {b₁, b₂}
    let V : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {1, α ^ 3, α ^ 4, α ^ 5}
    K.toSubmodule = Submodule.span (ZMod 2) {1, b₁, b₂} ∧
      Module.finrank (ZMod 2) K = 3 ∧
      reduceSubspace (ZMod 2) V ![1, b₁, b₂] = Submodule.span (ZMod 2) {1 + α ^ 3, 1 + α ^ 4} ∧
      Module.finrank (ZMod 2) (reduceSubspace (ZMod 2) V ![1, b₁, b₂]) = 2 ∧
      ∀ W : Submodule K E, W.restrictScalars (ZMod 2) ≠ reduceSubspace (ZMod 2) V ![1, b₁, b₂] := by
  intro b₁ b₂ K V
  obtain ⟨hK_sub, hK_dim, hK_fin⟩ := f64_subfield_props hα
  obtain ⟨hred_eq, hred_dim⟩ := f64_reduceSubspace_props hα
  refine ⟨hK_sub, hK_dim, hred_eq, hred_dim, fun W hW ↦ ?_⟩
  have : FiniteDimensional (ZMod 2) K := hK_fin
  have hmul := Module.finrank_mul_finrank (ZMod 2) K W
  have hW_dim : Module.finrank (ZMod 2) W = 2 := by
    change Module.finrank (ZMod 2) (W.restrictScalars (ZMod 2)) = 2
    rw [hW, hred_dim]
  rw [hK_dim, hW_dim] at hmul
  omega

/-- Concrete instantiation in $\mathbb{F}_{64} = \mathrm{GaloisField}\,2\,6$ showing that
reduction along an $\mathbb{F}_2$-basis of $\mathbb{F}_8$ whose inverses fail to span
$\mathbb{F}_8$ need not yield an $\mathbb{F}_8$-linear subspace. -/
theorem galoisField_2_6_reduction_not_subfieldLinear :
    ∃ (K : IntermediateField (ZMod 2) (GaloisField 2 6))
      (V : Submodule (ZMod 2) (GaloisField 2 6)) (b : Fin 3 → GaloisField 2 6),
      Module.finrank (ZMod 2) K = 3 ∧
      Submodule.span (ZMod 2) (Set.range b) = K.toSubmodule ∧
      Module.finrank (ZMod 2) (reduceSubspace (ZMod 2) V b) = 2 ∧
      ∀ W : Submodule K (GaloisField 2 6),
        W.restrictScalars (ZMod 2) ≠ reduceSubspace (ZMod 2) V b := by
  have hd6 : (X ^ 6 + X + 1 : Polynomial (ZMod 2)).natDegree = 6 := by compute_degree!
  obtain ⟨α, hα⟩ := exists_root_in_galoisField irreducible_X6_add_X_add_one hd6 (by decide)
  have hα' : α ^ 6 + α + 1 = 0 := by simpa [map_add, map_pow] using hα
  obtain ⟨hK_sub, hK_dim, _, hred_dim, hnotK⟩ := f64_reduction_not_subfieldLinear hα'
  set b₁ : GaloisField 2 6 := α + α ^ 2 + α ^ 3
  set b₂ : GaloisField 2 6 := α ^ 3 + α ^ 4
  refine ⟨IntermediateField.adjoin (ZMod 2) {b₁, b₂},
    Submodule.span (ZMod 2) {1, α ^ 3, α ^ 4, α ^ 5}, ![1, b₁, b₂], hK_dim, ?_, hred_dim, hnotK⟩
  rw [hK_sub]
  congr 1
  ext x; simp; tauto

end F64Example

end Papers.arxiv_2607_16890
