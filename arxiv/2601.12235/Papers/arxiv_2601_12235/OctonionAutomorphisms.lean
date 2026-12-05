module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koichi Inoue, "An alternative construction
   of the $G_2(2)$-graph", arXiv:2601.12235, https://arxiv.org/abs/2601.12235. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_12235/README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2601_12235.OctonionIdempotents
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.CrossProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate

/-!
# Automorphisms of `Octonion (ZMod 2)` and action on `g2TwoGraph`

This module defines the natural action of `RingAut (TauCeti.Octonion (ZMod 2))` on
`IdempotentPair` and the injective group homomorphism
`ringAutToGraphAut : RingAut (TauCeti.Octonion (ZMod 2)) →* SimpleGraph.Aut g2TwoGraph`,
constructs explicit generators (`swapVW`, `upperShear`, `lowerShear`, `gl3ToOctAut`), and proves
transitivity on `IdempotentPair` (`ringAut_transitive_idempotentPair`).
-/

public section

namespace Papers.arxiv_2601_12235

open Matrix

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private theorem zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl

private theorem ringAut_map_smul (g : RingAut (TauCeti.Octonion (ZMod 2)))
    (r : ZMod 2) (x : TauCeti.Octonion (ZMod 2)) : g (r • x) = r • g x := by
  rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp

/-! ### `G₂(2)` action on `IdempotentPair` and faithfulness -/

/-- Ring automorphisms of `Octonion (ZMod 2)` preserve nontrivial idempotents. -/
theorem ringAut_map_isNontrivialIdempotent (g : RingAut (TauCeti.Octonion (ZMod 2)))
    {e : TauCeti.Octonion (ZMod 2)} (he : IsNontrivialIdempotent e) :
    IsNontrivialIdempotent (g e) := by
  rw [isNontrivialIdempotent_iff] at he ⊢
  refine ⟨by rw [← map_mul, he.1], ?_, ?_⟩
  · intro h0
    exact he.2.1 (g.injective (h0.trans (map_zero g).symm))
  · intro h1
    exact he.2.2 (g.injective (h1.trans (map_one g).symm))

/-- Action of `RingAut (TauCeti.Octonion (ZMod 2))` on complementary idempotent pairs. -/
instance instMulActionRingAutIdempotentPair :
    MulAction (RingAut (TauCeti.Octonion (ZMod 2))) IdempotentPair where
  smul g p :=
    { carrier := p.carrier.map g.toEquiv.toEmbedding
      exists_idem := by
        obtain ⟨e, he, hc⟩ := p.exists_idem
        refine ⟨g e, ringAut_map_isNontrivialIdempotent g he, ?_⟩
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, hc, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨y, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (by simp)
        · rintro (rfl | rfl)
          · exact ⟨e, Or.inl rfl, rfl⟩
          · exact ⟨1 + e, Or.inr rfl, by simp⟩ }
  one_smul p := by
    ext x
    change x ∈ p.carrier.map (1 : RingAut _).toEquiv.toEmbedding ↔ x ∈ p.carrier
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  mul_smul g h p := by
    ext x
    change x ∈ p.carrier.map (g * h).toEquiv.toEmbedding ↔
      x ∈ (p.carrier.map h.toEquiv.toEmbedding).map g.toEquiv.toEmbedding
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨h y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩

/-- Membership characterization for `g • p`. -/
@[simp]
theorem mem_smul_iff (g : RingAut (TauCeti.Octonion (ZMod 2))) (p : IdempotentPair)
    (x : TauCeti.Octonion (ZMod 2)) : x ∈ g • p ↔ g.symm x ∈ p := by
  change x ∈ p.carrier.map g.toEquiv.toEmbedding ↔ g.symm x ∈ p.carrier
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨g.symm x, hx, g.apply_symm_apply x⟩

/-- Action of a ring automorphism on `mkPair`. -/
@[simp]
theorem smul_mkPair (g : RingAut (TauCeti.Octonion (ZMod 2)))
    (e : TauCeti.Octonion (ZMod 2)) (he : IsNontrivialIdempotent e) :
    g • mkPair e he = mkPair (g e) (ringAut_map_isNontrivialIdempotent g he) := by
  ext x
  rw [← mem_idempotentPair_iff, ← mem_idempotentPair_iff, mem_smul_iff, mem_mkPair_iff,
    mem_mkPair_iff]
  simp [RingEquiv.symm_apply_eq, map_add, map_one]

/-- Group homomorphism sending an octonion ring automorphism to its induced graph automorphism
of `g2TwoGraph`. -/
def ringAutToGraphAut :
    RingAut (TauCeti.Octonion (ZMod 2)) →* SimpleGraph.Aut g2TwoGraph where
  toFun g :=
    { toFun := fun p ↦ g • p
      invFun := fun p ↦ g⁻¹ • p
      left_inv := fun p ↦ by
        change g⁻¹ • (g • p) = p
        rw [← mul_smul, inv_mul_cancel, one_smul]
      right_inv := fun p ↦ by
        change g • (g⁻¹ • p) = p
        rw [← mul_smul, mul_inv_cancel, one_smul]
      map_rel_iff' := fun {p q} ↦ by
        simp only [Equiv.coe_fn_mk, g2TwoGraph_adj]
        constructor
        · rintro ⟨hne, e, hep, f, hfq, hef⟩
          refine ⟨fun hpq ↦ hne (congrArg (g • ·) hpq), g.symm e, (mem_smul_iff g p e).mp hep,
            g.symm f, (mem_smul_iff g q f).mp hfq, ?_⟩
          rw [← map_mul, hef, map_zero]
        · rintro ⟨hne, e, hep, f, hfq, hef⟩
          refine ⟨fun hpq ↦ hne (smul_left_cancel g hpq), g e, ?_, g f, ?_, ?_⟩
          · rw [mem_smul_iff]
            simpa using hep
          · rw [mem_smul_iff]
            simpa using hfq
          · rw [← map_mul, hef, map_zero] }
  map_one' := RelIso.ext fun p ↦ by
    change (1 : RingAut (TauCeti.Octonion (ZMod 2))) • p = p
    exact one_smul _ p
  map_mul' g h := RelIso.ext fun p ↦ by
    change (g * h) • p = g • (h • p)
    exact mul_smul g h p

/-- Pointwise evaluation of `ringAutToGraphAut`. -/
theorem ringAutToGraphAut_apply (g : RingAut (TauCeti.Octonion (ZMod 2))) (p : IdempotentPair) :
    ringAutToGraphAut g p = g • p := by
  rfl

/-- `RingAut (TauCeti.Octonion (ZMod 2))` acts faithfully on `g2TwoGraph`. -/
theorem ringAutToGraphAut_injective :
    Function.Injective ringAutToGraphAut := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hfix : ∀ p : IdempotentPair, g • p = p := by
    intro p
    have h := congrArg (fun φ : SimpleGraph.Aut g2TwoGraph ↦ φ p) hg
    rw [ringAutToGraphAut_apply] at h
    exact h
  have hpair : ∀ {e : TauCeti.Octonion (ZMod 2)} (he : IsNontrivialIdempotent e),
      g e = e ∨ g e = 1 + e := by
    intro e he
    have hmem : g e ∈ mkPair e he := by
      rw [← hfix (mkPair e he), smul_mkPair]
      exact (mem_mkPair_iff (g e) (ringAut_map_isNontrivialIdempotent g he) (g e)).mpr (Or.inl rfl)
    exact (mem_mkPair_iff e he (g e)).mp hmem
  have he₀ : g baseIdemp = baseIdemp := by
    rcases hpair isNontrivialIdempotent_baseIdemp with h | h
    · exact h
    · exfalso
      let e₁ : TauCeti.Octonion (ZMod 2) := ⟨1, 0, ![1, 0, 0], 0⟩
      let f₁ : TauCeti.Octonion (ZMod 2) := ⟨1, 0, 0, ![1, 0, 0]⟩
      have he₁ : IsNontrivialIdempotent e₁ := by
        simpa [e₁, zmod2_add_self] using
          mk_isNontrivialIdempotent 1 (v := ![1, 0, 0]) (w := 0) (by simp)
      have hf₁ : IsNontrivialIdempotent f₁ := by
        simpa [f₁, zmod2_add_self] using
          mk_isNontrivialIdempotent 1 (v := 0) (w := ![1, 0, 0]) (by simp)
      have he₀e₁ : baseIdemp * e₁ = e₁ := by
        refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, e₁]
      have h1e₀e₁ : (1 + baseIdemp) * e₁ = 0 := by
        refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, e₁, zmod2_add_self]
      have hf₁e₀ : f₁ * baseIdemp = f₁ := by
        refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, f₁]
      have hf₁1e₀ : f₁ * (1 + baseIdemp) = 0 := by
        refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, f₁, zmod2_add_self]
      have hge₁ : g e₁ = 1 + e₁ := by
        rcases hpair he₁ with h1 | h1
        · have hmul := congrArg g he₀e₁
          rw [map_mul, h, h1, h1e₀e₁] at hmul
          exact absurd hmul.symm (isNontrivialIdempotent_iff e₁ |>.mp he₁).2.1
        · exact h1
      have hgf₁ : g f₁ = 1 + f₁ := by
        rcases hpair hf₁ with h1 | h1
        · have hmul := congrArg g hf₁e₀
          rw [map_mul, h, h1, hf₁1e₀] at hmul
          exact absurd hmul.symm (isNontrivialIdempotent_iff f₁ |>.mp hf₁).2.1
        · exact h1
      have he₁f₁ : e₁ * f₁ = 0 := by
        refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
        · simp only [TauCeti.Octonion.mul_a, e₁, f₁, dotProduct, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mul_one, mul_zero,
            add_zero]
          exact zmod2_add_self 1
        · simp [e₁, f₁]
        · simp [e₁, f₁]
        · simp [e₁, f₁]
      have h0 : g e₁ * g f₁ = 0 := by
        rw [← map_mul, he₁f₁, map_zero]
      rw [hge₁, hgf₁, add_mul, mul_add, mul_add, one_mul, mul_one, he₁f₁, add_zero] at h0
      have ha := congrArg TauCeti.Octonion.a h0
      simp [e₁, f₁, zmod2_add_self] at ha
  have hgv : ∀ v : Fin 3 → ZMod 2, g ⟨1, 0, v, 0⟩ = ⟨1, 0, v, 0⟩ := by
    intro v
    let ev : TauCeti.Octonion (ZMod 2) := ⟨1, 0, v, 0⟩
    have hev : IsNontrivialIdempotent ev := by
      simpa [ev, zmod2_add_self] using mk_isNontrivialIdempotent 1 (v := v) (w := 0) (by simp)
    rcases hpair hev with h | h
    · exact h
    · exfalso
      have he₀ev : baseIdemp * ev = ev := by
        refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, ev]
      have hmul := congrArg g he₀ev
      rw [map_mul, he₀, h] at hmul
      have hb := congrArg TauCeti.Octonion.b hmul
      simp [baseIdemp_def, ev] at hb
  have hgw : ∀ w : Fin 3 → ZMod 2, g ⟨1, 0, 0, w⟩ = ⟨1, 0, 0, w⟩ := by
    intro w
    let fw : TauCeti.Octonion (ZMod 2) := ⟨1, 0, 0, w⟩
    have hfw : IsNontrivialIdempotent fw := by
      simpa [fw, zmod2_add_self] using mk_isNontrivialIdempotent 1 (v := 0) (w := w) (by simp)
    rcases hpair hfw with h | h
    · exact h
    · exfalso
      have hfw₀ : fw * baseIdemp = fw := by
        refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, fw]
      have hmul := congrArg g hfw₀
      rw [map_mul, he₀, h] at hmul
      have hb := congrArg TauCeti.Octonion.b hmul
      simp [baseIdemp_def, fw] at hb
  refine RingEquiv.ext fun x ↦ ?_
  have hdecomp : x = (x.a + x.b) • baseIdemp + x.b • 1 + (⟨1, 0, x.v, 0⟩ + baseIdemp) +
      (⟨1, 0, 0, x.w⟩ + baseIdemp) := by
    refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
    · simp only [TauCeti.Octonion.add_a, TauCeti.Octonion.smul_a, baseIdemp_a,
        TauCeti.Octonion.one_a, smul_eq_mul, mul_one]
      have h1 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
      calc x.a = x.a + (x.b + x.b) + (1 + 1) + (1 + 1) := by
            rw [zmod2_add_self, add_zero, h1, add_zero, add_zero]
        _ = x.a + x.b + x.b + (1 + 1) + (1 + 1) := by ring
    · simp only [TauCeti.Octonion.add_b, TauCeti.Octonion.smul_b, baseIdemp_b,
        TauCeti.Octonion.one_b, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    · simp only [TauCeti.Octonion.add_v, TauCeti.Octonion.smul_v, baseIdemp_v,
        TauCeti.Octonion.one_v, smul_zero, add_zero, zero_add]
    · simp only [TauCeti.Octonion.add_w, TauCeti.Octonion.smul_w, baseIdemp_w,
        TauCeti.Octonion.one_w, smul_zero, add_zero, zero_add]
  conv_lhs => rw [hdecomp]
  simp only [map_add, ringAut_map_smul, he₀, map_one, hgv, hgw]
  exact hdecomp.symm

/-! ### Explicit `G₂(2)` generators -/

/-- The diagonal-and-vector swap automorphism `⟨a, b, v, w⟩ ↦ ⟨b, a, w, v⟩` of
`TauCeti.Octonion (ZMod 2)`. -/
def swapVW : RingAut (TauCeti.Octonion (ZMod 2)) where
  toFun x := ⟨x.b, x.a, x.w, x.v⟩
  invFun x := ⟨x.b, x.a, x.w, x.v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> rfl
  map_mul' x y := by
    refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp only [TauCeti.Octonion.mul_w, TauCeti.Octonion.mul_v, sub_eq_add_neg]
      rw [neg_eq_iff_add_eq_zero.mpr (by ext i; exact zmod2_add_self _)]
      rw [add_comm (y.a • x.w)]
    · simp only [TauCeti.Octonion.mul_v, TauCeti.Octonion.mul_w, sub_eq_add_neg]
      rw [neg_eq_iff_add_eq_zero.mpr (by ext i; exact zmod2_add_self _)]
      rw [add_comm (x.a • y.v)]

@[simp]
theorem swapVW_apply (x : TauCeti.Octonion (ZMod 2)) :
    swapVW x = ⟨x.b, x.a, x.w, x.v⟩ := by
  rfl

/-- `swapVW` fixes `baseIdempPair`. -/
theorem swapVW_smul_baseIdempPair : swapVW • baseIdempPair = baseIdempPair := by
  rw [baseIdempPair_def, smul_mkPair]
  have h : swapVW baseIdemp = 1 + baseIdemp := by
    refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, zmod2_add_self]
  rw [← mkPair_one_add baseIdemp isNontrivialIdempotent_baseIdemp]
  exact ((mkPair_eq_iff (one_add_mem_of_isNontrivialIdempotent isNontrivialIdempotent_baseIdemp)
    (ringAut_map_isNontrivialIdempotent swapVW
      isNontrivialIdempotent_baseIdemp)).mpr (Or.inl h)).symm

private theorem oct_ext_coords {x y : TauCeti.Octonion (ZMod 2)}
    (ha : x.a = y.a) (hb : x.b = y.b)
    (hv₀ : x.v 0 = y.v 0) (hv₁ : x.v 1 = y.v 1) (hv₂ : x.v 2 = y.v 2)
    (hw₀ : x.w 0 = y.w 0) (hw₁ : x.w 1 = y.w 1) (hw₂ : x.w 2 = y.w 2) : x = y := by
  refine TauCeti.Octonion.ext ha hb (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i
    exacts [hv₀, hv₁, hv₂]
  · fin_cases i
    exacts [hw₀, hw₁, hw₂]

private theorem cross_dot_self_zero (u v : Fin 3 → ZMod 2) : (u ⨯₃ v) ⬝ᵥ u = 0 := by
  rw [dotProduct_comm, ← triple_product_permutation, cross_self, dotProduct_zero]

private theorem dot_cross_self_zero (u v : Fin 3 → ZMod 2) : u ⬝ᵥ (u ⨯₃ v) = 0 := by
  rw [dotProduct_comm, cross_dot_self_zero]

private def upperShearFun (z : Fin 3 → ZMod 2) (x : TauCeti.Octonion (ZMod 2)) :
    TauCeti.Octonion (ZMod 2) :=
  ⟨x.a + x.w ⬝ᵥ z, x.b + x.w ⬝ᵥ z, x.v + (x.a + x.b + x.w ⬝ᵥ z) • z, x.w + z ⨯₃ x.v⟩

private theorem upperShearFun_invol (z : Fin 3 → ZMod 2) (x : TauCeti.Octonion (ZMod 2)) :
    upperShearFun z (upperShearFun z x) = x := by
  have h1 : (x.w + z ⨯₃ x.v) ⬝ᵥ z = x.w ⬝ᵥ z := by
    rw [add_dotProduct, dotProduct_comm (z ⨯₃ x.v) z, dot_cross_self_zero, add_zero]
  have h2 : (x.a + x.w ⬝ᵥ z) + (x.b + x.w ⬝ᵥ z) + (x.w + z ⨯₃ x.v) ⬝ᵥ z =
      x.a + x.b + x.w ⬝ᵥ z := by
    rw [h1]
    calc (x.a + x.w ⬝ᵥ z) + (x.b + x.w ⬝ᵥ z) + x.w ⬝ᵥ z
        = x.a + x.b + (x.w ⬝ᵥ z + x.w ⬝ᵥ z) + x.w ⬝ᵥ z := by ring
      _ = x.a + x.b + x.w ⬝ᵥ z := by rw [zmod2_add_self, add_zero]
  refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
  · simp only [upperShearFun, h1, add_assoc, zmod2_add_self, add_zero]
  · simp only [upperShearFun, h1, add_assoc, zmod2_add_self, add_zero]
  · simp only [upperShearFun, h2]
    ext i
    simp [add_assoc, zmod2_add_self]
  · simp only [upperShearFun, map_add, map_smul, cross_self, smul_zero, add_zero]
    ext i
    simp [add_assoc, zmod2_add_self]

private theorem upperShearFun_mul (z : Fin 3 → ZMod 2) (x y : TauCeti.Octonion (ZMod 2)) :
    upperShearFun z (x * y) = upperShearFun z x * upperShearFun z y := by
  refine oct_ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [upperShearFun, TauCeti.Octonion.mul_a, TauCeti.Octonion.mul_b,
      TauCeti.Octonion.mul_v, TauCeti.Octonion.mul_w, vec3_dotProduct, cross_apply,
      Matrix.vecHead, Matrix.vecTail, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Matrix.add_cons, Matrix.empty_add_empty, Matrix.smul_cons, Matrix.smul_empty,
      Matrix.cons_dotProduct, Matrix.dotProduct_of_isEmpty, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_dotProduct, dotProduct_add, dotProduct_cons,
      smul_dotProduct, dotProduct_smul, smul_add, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, add_zero, sub_eq_add_neg, zmod2_neg_eq]
     ring_nf
     simp only [zmod2_two_eq_zero, mul_zero, add_zero])

/-- Upper shear automorphism `x ↦ ⟨a + w⬝z, b + w⬝z, v + (a + b + w⬝z)•z, w + z ⨯₃ v⟩`. -/
def upperShear (z : Fin 3 → ZMod 2) : RingAut (TauCeti.Octonion (ZMod 2)) where
  toFun := upperShearFun z
  invFun := upperShearFun z
  left_inv := upperShearFun_invol z
  right_inv := upperShearFun_invol z
  map_mul' := upperShearFun_mul z
  map_add' x y := by
    refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
    · simp [upperShearFun, add_dotProduct]; ring
    · simp [upperShearFun, add_dotProduct]; ring
    · simp only [upperShearFun, TauCeti.Octonion.add_a, TauCeti.Octonion.add_b,
        TauCeti.Octonion.add_v, TauCeti.Octonion.add_w, add_dotProduct]
      module
    · simp only [upperShearFun, TauCeti.Octonion.add_v, TauCeti.Octonion.add_w, map_add]
      module

@[simp]
theorem upperShear_apply (z : Fin 3 → ZMod 2) (x : TauCeti.Octonion (ZMod 2)) :
    upperShear z x =
      ⟨x.a + x.w ⬝ᵥ z, x.b + x.w ⬝ᵥ z, x.v + (x.a + x.b + x.w ⬝ᵥ z) • z, x.w + z ⨯₃ x.v⟩ := by
  rfl

/-- Lower shear automorphism `swapVW * upperShear z * swapVW`. -/
def lowerShear (z : Fin 3 → ZMod 2) : RingAut (TauCeti.Octonion (ZMod 2)) :=
  swapVW * upperShear z * swapVW

/-- Definitional unfolding of `lowerShear`. -/
theorem lowerShear_def (z : Fin 3 → ZMod 2) :
    lowerShear z = swapVW * upperShear z * swapVW := by
  rfl

/-- Explicit action of `lowerShear z` on an octonion `x`. -/
@[simp]
theorem lowerShear_apply (z : Fin 3 → ZMod 2) (x : TauCeti.Octonion (ZMod 2)) :
    lowerShear z x =
      ⟨x.a + x.v ⬝ᵥ z, x.b + x.v ⬝ᵥ z, x.v + z ⨯₃ x.w, x.w + (x.a + x.b + x.v ⬝ᵥ z) • z⟩ := by
  rw [lowerShear_def, RingAut.mul_apply, RingAut.mul_apply, swapVW_apply, upperShear_apply,
    swapVW_apply]
  refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp [add_comm]

/-- Action of `lowerShear w * upperShear v` on `baseIdemp` when `v ⬝ᵥ w = 0`. -/
theorem lowerShear_upperShear_baseIdemp {v w : Fin 3 → ZMod 2} (hvw : v ⬝ᵥ w = 0) :
    (lowerShear w * upperShear v) baseIdemp = ⟨1, 0, v, w⟩ := by
  rw [RingAut.mul_apply]
  refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_
  · simp [baseIdemp_def, hvw]
  · simp [baseIdemp_def, hvw]
  · simp [baseIdemp_def]
  · simp [baseIdemp_def, hvw]

private theorem gl3_zmod2_det_eq_one (A : GL (Fin 3) (ZMod 2)) :
    (A : Matrix (Fin 3) (Fin 3) (ZMod 2)).det = 1 := by
  have hmul : (A : Matrix (Fin 3) (Fin 3) (ZMod 2)).det *
      ((A⁻¹ : GL (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2)).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rcases zmod2_eq_zero_or_one (A : Matrix (Fin 3) (Fin 3) (ZMod 2)).det with h | h
  · simp [h] at hmul
  · exact h

private theorem gl3_mulVec_cross (A : GL (Fin 3) (ZMod 2)) (u v : Fin 3 → ZMod 2) :
    ((A : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ u) ⨯₃
        ((A : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ v) =
      ((Matrix.GeneralLinearGroup.inverseTranspose A : GL (Fin 3) (ZMod 2)) :
        Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ (u ⨯₃ v) := by
  rw [Matrix.mulVec_cross_mulVec, ← Matrix.GeneralLinearGroup.coe_adjugate,
    (Matrix.GeneralLinearGroup.adjugate_eq_inv_iff).mpr (gl3_zmod2_det_eq_one A),
    ← Matrix.GeneralLinearGroup.coe_inverseTranspose]

private theorem gl3_dotProduct_inverseTranspose (A : GL (Fin 3) (ZMod 2))
    (u v : Fin 3 → ZMod 2) :
    ((A : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ u) ⬝ᵥ
        (((Matrix.GeneralLinearGroup.inverseTranspose A : GL (Fin 3) (ZMod 2)) :
          Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mulVec]

private def gl3ToOctAutFun (A : GL (Fin 3) (ZMod 2)) :
    RingAut (TauCeti.Octonion (ZMod 2)) where
  toFun x := ⟨x.a, x.b, (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ x.v,
    ((Matrix.GeneralLinearGroup.inverseTranspose A : GL (Fin 3) (ZMod 2)) :
      Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ x.w⟩
  invFun x := ⟨x.a, x.b, ((A⁻¹ : GL (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ x.v,
    ((Matrix.GeneralLinearGroup.inverseTranspose A⁻¹ : GL (Fin 3) (ZMod 2)) :
      Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ x.w⟩
  left_inv x := by
    refine TauCeti.Octonion.ext rfl rfl ?_ ?_ <;> dsimp only
    · rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
        Units.val_one, Matrix.one_mulVec]
  right_inv x := by
    refine TauCeti.Octonion.ext rfl rfl ?_ ?_ <;> dsimp only
    · rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Matrix.one_mulVec]
  map_add' _ _ := by
    refine TauCeti.Octonion.ext rfl rfl ?_ ?_ <;> dsimp only
    · exact Matrix.mulVec_add _ _ _
    · exact Matrix.mulVec_add _ _ _
  map_mul' x y := by
    refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> dsimp only
    · simp only [TauCeti.Octonion.mul_a, gl3_dotProduct_inverseTranspose]
    · simp only [TauCeti.Octonion.mul_b]
      rw [dotProduct_comm _ (((A : GL (Fin 3) (ZMod 2)) :
          Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ y.v),
        gl3_dotProduct_inverseTranspose, dotProduct_comm]
    · simp only [TauCeti.Octonion.mul_v, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [gl3_mulVec_cross (Matrix.GeneralLinearGroup.inverseTranspose A) x.w y.w,
        Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose]
    · simp only [TauCeti.Octonion.mul_w, Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [gl3_mulVec_cross A x.v y.v]

/-- Embedding of `GL(3, 2)` into `G₂(2) = RingAut (TauCeti.Octonion (ZMod 2))` via
`⟨a, b, v, w⟩ ↦ ⟨a, b, A *ᵥ v, (A⁻¹)ᵀ *ᵥ w⟩`. -/
def gl3ToOctAut : GL (Fin 3) (ZMod 2) →* RingAut (TauCeti.Octonion (ZMod 2)) where
  toFun := gl3ToOctAutFun
  map_one' := RingEquiv.ext fun x ↦ by
    refine TauCeti.Octonion.ext rfl rfl ?_ ?_
    · simp [gl3ToOctAutFun]
    · simp [gl3ToOctAutFun]
  map_mul' A B := RingEquiv.ext fun x ↦ by
    refine TauCeti.Octonion.ext rfl rfl ?_ ?_
    · simp [gl3ToOctAutFun, Units.val_mul, Matrix.mulVec_mulVec]
    · simp [gl3ToOctAutFun, Units.val_mul, Matrix.mulVec_mulVec]

@[simp]
theorem gl3ToOctAut_apply (A : GL (Fin 3) (ZMod 2)) (x : TauCeti.Octonion (ZMod 2)) :
    gl3ToOctAut A x =
      ⟨x.a, x.b, (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ x.v,
        ((Matrix.GeneralLinearGroup.inverseTranspose A : GL (Fin 3) (ZMod 2)) :
          Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ x.w⟩ := by
  rfl

/-- `gl3ToOctAut` is injective. -/
theorem gl3ToOctAut_injective : Function.Injective gl3ToOctAut := by
  rw [injective_iff_map_eq_one]
  intro A hA
  ext i j
  have hv := congrArg (fun g : RingAut (TauCeti.Octonion (ZMod 2)) ↦
    (g ⟨0, 0, Pi.single j (1 : ZMod 2), 0⟩).v i) hA
  simp only [gl3ToOctAut_apply, Matrix.mulVec_single_one, RingAut.one_apply] at hv
  have hv' : (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j = if i = j then (1 : ZMod 2) else 0 := by
    simpa [Matrix.col_apply, Pi.single_apply] using hv
  rw [hv', Units.val_one, Matrix.one_apply]

/-- `gl3ToOctAut A` stabilizes `baseIdempPair`. -/
theorem gl3ToOctAut_smul_baseIdempPair (A : GL (Fin 3) (ZMod 2)) :
    gl3ToOctAut A • baseIdempPair = baseIdempPair := by
  rw [baseIdempPair_def, smul_mkPair]
  have h : gl3ToOctAut A baseIdemp = baseIdemp := by
    refine TauCeti.Octonion.ext rfl rfl ?_ ?_ <;> simp [baseIdemp_def]
  exact ((mkPair_eq_iff isNontrivialIdempotent_baseIdemp
    (ringAut_map_isNontrivialIdempotent _ isNontrivialIdempotent_baseIdemp)).mpr (Or.inl h)).symm

/-- Construct an invertible `3 × 3` binary matrix from `M.det = 1`. -/
def gl3OfDetOne (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hdet : M.det = 1) :
    GL (Fin 3) (ZMod 2) :=
  ⟨M, M.adjugate, by rw [Matrix.mul_adjugate, hdet, one_smul],
    by rw [Matrix.adjugate_mul, hdet, one_smul]⟩

@[simp]
theorem coe_gl3OfDetOne (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hdet : M.det = 1) :
    (gl3OfDetOne M hdet : Matrix (Fin 3) (Fin 3) (ZMod 2)) = M := by
  rfl

/-- Any orthogonal nonzero pair `(v, w)` is the image of `(e₂, e₁)` under some `A ∈ GL(3, 2)`
and its inverse-transpose. -/
theorem exists_gl3_map_e2_e1 {v w : Fin 3 → ZMod 2}
    (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ⬝ᵥ w = 0) :
    ∃ A : GL (Fin 3) (ZMod 2),
      (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ ![0, 0, 1] = v ∧
      ((Matrix.GeneralLinearGroup.inverseTranspose A : GL (Fin 3) (ZMod 2)) :
        Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ ![0, 1, 0] = w := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  have hwj : w j = 1 := (zmod2_eq_zero_or_one (w j)).resolve_left hj
  let c₁ : Fin 3 → ZMod 2 := Pi.single j 1
  have hc₁w : c₁ ⬝ᵥ w = 1 := by simp [c₁, hwj]
  have hvc₁ : v ≠ c₁ := by
    rintro rfl
    rw [hc₁w] at hvw
    exact one_ne_zero hvw
  let u : Fin 3 → ZMod 2 := c₁ ⨯₃ v
  have hu0 : u ≠ 0 := by
    intro hu
    apply hvc₁
    have hcc : (c₁ ⨯₃ v) ⨯₃ c₁ = (c₁ ⬝ᵥ c₁) • v - (v ⬝ᵥ c₁) • c₁ :=
      cross_cross_eq_smul_sub_smul c₁ v c₁
    have hc₁1 : c₁ ⬝ᵥ c₁ = 1 := by simp [c₁]
    have hu' : c₁ ⨯₃ v = 0 := hu
    rw [hu', map_zero, LinearMap.zero_apply, hc₁1, one_smul, eq_comm, sub_eq_zero] at hcc
    rcases zmod2_eq_zero_or_one (v ⬝ᵥ c₁) with hvc | hvc
    · rw [hvc, zero_smul] at hcc
      exact absurd hcc hv
    · rw [hvc, one_smul] at hcc
      exact hcc
  have huw : u ≠ w := by
    intro h
    have h1 : u ⬝ᵥ c₁ = 0 := cross_dot_self_zero c₁ v
    rw [h, dotProduct_comm, hc₁w] at h1
    exact one_ne_zero h1
  obtain ⟨k, hkuw⟩ := Function.ne_iff.mp huw
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hu0
  have hum : u m = 1 := (zmod2_eq_zero_or_one (u m)).resolve_left hm
  have hc₀ : ∃ c₀ : Fin 3 → ZMod 2, c₀ ⬝ᵥ w = 0 ∧ c₀ ⬝ᵥ u = 1 := by
    rcases zmod2_eq_zero_or_one (w k) with hwk | hwk
    · have huk : u k = 1 :=
        (zmod2_eq_zero_or_one (u k)).resolve_left (by rw [hwk] at hkuw; exact hkuw)
      exact ⟨Pi.single k 1, by simp [hwk], by simp [huk]⟩
    · have huk : u k = 0 :=
        (zmod2_eq_zero_or_one (u k)).resolve_right (by rw [hwk] at hkuw; exact hkuw)
      rcases zmod2_eq_zero_or_one (w m) with hwm | hwm
      · exact ⟨Pi.single m 1, by simp [hwm], by simp [hum]⟩
      · refine ⟨Pi.single k 1 + Pi.single m 1, ?_, ?_⟩
        · simp [add_dotProduct, hwk, hwm, zmod2_add_self]
        · simp [add_dotProduct, huk, hum]
  obtain ⟨c₀, hc₀w, hc₀u⟩ := hc₀
  let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := (Matrix.of ![c₀, c₁, v])ᵀ
  have hdet : M.det = 1 := by
    rw [Matrix.det_transpose]
    change Matrix.det ![c₀, c₁, v] = 1
    rw [← triple_product_eq_det]
    exact hc₀u
  obtain ⟨A, hA⟩ : ∃ A : GL (Fin 3) (ZMod 2), (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) = M :=
    ⟨gl3OfDetOne M hdet, coe_gl3OfDetOne M hdet⟩
  refine ⟨A, ?_, ?_⟩
  · rw [hA]
    ext i
    simp [M, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  · have hMT_eq : Mᵀ = Matrix.of ![c₀, c₁, v] := Matrix.transpose_transpose _
    have hMT : Mᵀ *ᵥ w = ![0, 1, 0] := by
      rw [hMT_eq]
      ext i
      fin_cases i
      · simpa [Matrix.mulVec] using hc₀w
      · simpa [Matrix.mulVec] using hc₁w
      · simpa [Matrix.mulVec] using dotProduct_comm w v ▸ hvw
    have hinv : ((Matrix.GeneralLinearGroup.inverseTranspose A : GL (Fin 3) (ZMod 2)) :
        Matrix (Fin 3) (Fin 3) (ZMod 2)) * Mᵀ = 1 := by
      rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← hA, ← Matrix.transpose_mul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
    calc ((Matrix.GeneralLinearGroup.inverseTranspose A : GL (Fin 3) (ZMod 2)) :
          Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ ![0, 1, 0]
        = ((Matrix.GeneralLinearGroup.inverseTranspose A : GL (Fin 3) (ZMod 2)) :
          Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ (Mᵀ *ᵥ w) := by rw [hMT]
      _ = (((Matrix.GeneralLinearGroup.inverseTranspose A : GL (Fin 3) (ZMod 2)) :
          Matrix (Fin 3) (Fin 3) (ZMod 2)) * Mᵀ) *ᵥ w := Matrix.mulVec_mulVec _ _ _
      _ = w := by rw [hinv, Matrix.one_mulVec]

/-- `RingAut (TauCeti.Octonion (ZMod 2))` acts transitively on `IdempotentPair`. -/
theorem ringAut_transitive_idempotentPair (p q : IdempotentPair) :
    ∃ g : RingAut (TauCeti.Octonion (ZMod 2)), g • p = q := by
  have hbase : ∀ r : IdempotentPair,
      ∃ g : RingAut (TauCeti.Octonion (ZMod 2)), g • baseIdempPair = r := by
    intro r
    let v := (equivOrthogonalVecPairs r).1.1
    let w := (equivOrthogonalVecPairs r).1.2
    have hvw : v ⬝ᵥ w = 0 := (equivOrthogonalVecPairs r).2
    refine ⟨lowerShear w * upperShear v, ?_⟩
    rw [baseIdempPair_def, smul_mkPair, eq_mkPair_equiv r, mkPair10_def]
    exact (mkPair_eq_iff _ _).mpr (Or.inl (lowerShear_upperShear_baseIdemp hvw).symm)
  obtain ⟨gp, hgp⟩ := hbase p
  obtain ⟨gq, hgq⟩ := hbase q
  refine ⟨gq * gp⁻¹, ?_⟩
  rw [mul_smul, ← hgp, inv_smul_smul, hgq]

end Papers.arxiv_2601_12235
