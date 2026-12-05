module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.Context

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Basic Extended Clifford Rules, Universe Lifting, and Isomorphism Transport

This module provides foundational infrastructure for the extended Clifford ZX-calculus rules
(Figure 2 of Kissinger & van de Wetering, `arXiv:2603.09580`):

- Algebraic helpers (`neg_one_pow_zmod2_sum`, `sum_neg_one_pow_fin`, `sum_prod_neg_one_pow`,
  `inv_sqrt_two_sq`, `sqrt_two_ne_zero`, `exp_neg_I_pi_div_four_mul`).
- Universe lifting `ZXDiagram.ulift` with `eval_ulift`, `isClifford_ulift_iff`, and
  `boundaryWebSubspace_ulift`.
- Diagram-isomorphism transport `DiagramIso.mapPauli` and `DiagramIso.hasZXFlow_iff`.
- Unified `SpiderColor`, `spiderDiagram`, `emptyDiagram`, and exact semantics for rules `(id)`,
  `(s1)`, `(s2)`, and `(h)` (`hCancelDiagram`, `hEulerDiagram`).

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.1 (Figure 2) and Appendix D.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

universe u v

/-! ### 1. Algebraic helpers for ZX-rule semantics -/

/-- Every element of `ZMod 2` is literally `0` or `1`. -/
theorem zmod2_eq_zero_or_one (v : ZMod 2) : v = 0 ∨ v = 1 := by
  fin_cases v <;> [left; right] <;> rfl

/-- `(-1)^(∑ f i) = ∏ (-1)^(f i)` over `ZMod 2`. -/
theorem neg_one_pow_zmod2_sum {ι : Type*} [Fintype ι] (f : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ i : ι, f i).val = ∏ i : ι, (-1 : ℂ) ^ (f i).val := by
  classical
  have h : ∀ s : Finset ι, (-1 : ℂ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℂ) ^ (f i).val := by
    intro s
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_zmod2_add, ih]
  exact h Finset.univ

/-- Sum of `(-1)^(∑ c i)` over `c : Fin k → ZMod 2` vanishes whenever `k > 0`. -/
theorem sum_neg_one_pow_fin {k : ℕ} (hk : 0 < k) :
    ∑ c : Fin k → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin k, c i).val = 0 := by
  let i₀ : Fin k := ⟨0, hk⟩
  let flip : (Fin k → ZMod 2) ≃ (Fin k → ZMod 2) :=
    { toFun := fun c ↦ Function.update c i₀ (c i₀ + 1)
      invFun := fun c ↦ Function.update c i₀ (c i₀ + 1)
      left_inv := fun c ↦ by
        funext i
        by_cases h : i = i₀
        · subst h; simp only [Function.update_self]; ring_nf
          have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2, zero_add]
        · simp [Function.update_of_ne h]
      right_inv := fun c ↦ by
        funext i
        by_cases h : i = i₀
        · subst h; simp only [Function.update_self]; ring_nf
          have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2, zero_add]
        · simp [Function.update_of_ne h] }
  have hflip : ∀ c : Fin k → ZMod 2,
      (-1 : ℂ) ^ (∑ i : Fin k, flip c i).val = -((-1 : ℂ) ^ (∑ i : Fin k, c i).val) := by
    intro c
    have hsum : (∑ i : Fin k, flip c i) = (∑ i : Fin k, c i) + 1 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ flip c i) (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ c i) (Finset.mem_univ i₀)
      have hrest : ∑ i ∈ Finset.univ.erase i₀, flip c i = ∑ i ∈ Finset.univ.erase i₀, c i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [← h1, ← h2, hrest]
      change (c i₀ + 1) + _ = (c i₀ + _) + 1
      ring
    rw [hsum, neg_one_pow_zmod2_add]
    have h1 : (1 : ZMod 2).val = 1 := rfl
    rw [h1]; ring
  have hS : (∑ c : Fin k → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin k, c i).val) =
      -(∑ c : Fin k → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin k, c i).val) := by
    conv_lhs => rw [← Equiv.sum_comp flip]
    simp_rw [hflip, Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * (∑ c : Fin k → ZMod 2, (-1 : ℂ) ^ (∑ i : Fin k, c i).val) = 0 := by
    linear_combination hS
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Walsh–Hadamard orthogonality sum over `ι → ZMod 2`. -/
theorem sum_prod_neg_one_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ZMod 2) :
    (∑ a : ι → ZMod 2, ∏ i : ι, (-1 : ℂ) ^ (x i * a i).val) =
      if ∀ i, x i = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  classical
  rw [← Fintype.prod_sum (fun i (b : ZMod 2) ↦ (-1 : ℂ) ^ (x i * b).val)]
  have hterm : ∀ i : ι, (∑ b : ZMod 2, (-1 : ℂ) ^ (x i * b).val) =
      if x i = 0 then (2 : ℂ) else 0 := by
    intro i
    have h01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [h01, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    generalize x i = v
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod2_eq_zero_or_one v with rfl | rfl <;> simp only [mul_zero, mul_one,
      ZMod.val_zero, hval1, pow_zero, pow_one, ↓reduceIte,
      (by decide : (1 : ZMod 2) ≠ 0)] <;> norm_num
  simp_rw [hterm]
  by_cases hx : ∀ i, x i = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    push Not at hx
    obtain ⟨i₀, hi₀⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- `((√2 : ℂ)⁻¹)^2 = 2⁻¹`. -/
theorem inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [inv_pow, h]

/-- `(√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 2⁻¹`. -/
private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← sq, inv_sqrt_two_sq]

/-- `(√2 : ℂ) ≠ 0`. -/
theorem sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

/-- `e^{-iπ/4} (1 + i) = √2`. -/
theorem exp_neg_I_pi_div_four_mul :
    Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * (1 + Complex.I) = (Real.sqrt 2 : ℂ) := by
  have harg : -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hcos : Complex.cos ((-(Real.pi / 4) : ℝ) : ℂ) = (Real.sqrt 2 / 2 : ℝ) := by
    rw [← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_four]
  have hsin : Complex.sin ((-(Real.pi / 4) : ℝ) : ℂ) = -(Real.sqrt 2 / 2 : ℝ) := by
    rw [← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi_div_four]
    push_cast; ring
  rw [hcos, hsin]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(Real.sqrt 2 : ℂ) / 2 * hI

/-! ### 2. Universe lifting and isomorphism transport -/

namespace ZXDiagram

variable {n m : ℕ}

/-- Lift a `ZXDiagram` to a higher universe level without changing its combinatorics or
semantics. -/
@[expose]
def ulift.{a, b} (D : ZXDiagram.{a} n m) : ZXDiagram.{max a b} n m where
  Node := ULift.{b} D.Node
  Wire := ULift.{b} D.Wire
  adj ν w := D.adj ν.down w.down
  decAdj ν w := D.decAdj ν.down w.down
  nodeType ν := D.nodeType ν.down
  phase ν := D.phase ν.down
  inputs := D.inputs.trans ⟨ULift.up, fun _ _ h ↦ ULift.up.inj h⟩
  outputs := D.outputs.trans ⟨ULift.up, fun _ _ h ↦ ULift.up.inj h⟩
  scalar := D.scalar
  phase_H ν h := D.phase_H ν.down h
  card_adj_H ν h := by
    rw [← D.card_adj_H ν.down h]
    refine Finset.card_bij (fun w _ ↦ w.down)
      (fun w hw ↦ by simpa using hw)
      (fun a _ b _ hab ↦ ULift.ext hab)
      (fun w hw ↦ ⟨ULift.up w, by simpa using hw, rfl⟩)
  wire_endpoints w := by
    have hD := D.wire_endpoints w.down
    have hcard : (Finset.univ.filter fun ν : ULift.{b} D.Node ↦ D.adj ν.down w.down).card =
        (Finset.univ.filter fun ν : D.Node ↦ D.adj ν w.down).card :=
      Finset.card_bij (fun ν _ ↦ ν.down) (fun ν hν ↦ by simpa using hν)
        (fun a _ b _ hab ↦ ULift.ext hab) (fun ν hν ↦ ⟨ULift.up ν, by simpa using hν, rfl⟩)
    have hI : (w ∈ Set.range (D.inputs.trans ⟨ULift.up, fun _ _ h ↦ ULift.up.inj h⟩)) ↔
        (w.down ∈ Set.range D.inputs) := by
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, congrArg ULift.down hi⟩
      · rintro ⟨i, hi⟩; exact ⟨i, ULift.ext hi⟩
    have hO : (w ∈ Set.range (D.outputs.trans ⟨ULift.up, fun _ _ h ↦ ULift.up.inj h⟩)) ↔
        (w.down ∈ Set.range D.outputs) := by
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j, congrArg ULift.down hj⟩
      · rintro ⟨j, hj⟩; exact ⟨j, ULift.ext hj⟩
    rw [hcard]
    simp only [hI, hO]
    exact hD

private def uliftNode (D : ZXDiagram.{u} n m) : D.Node ≃ (D.ulift.{u, v}).Node :=
  Equiv.ulift.symm

private def uliftWire (D : ZXDiagram.{u} n m) : D.Wire ≃ (D.ulift.{u, v}).Wire :=
  Equiv.ulift.symm

private theorem ulift_adjWires_map (D : ZXDiagram.{u} n m) (ν : D.Node) :
    (D.ulift.{u, v}).adjWires (D.uliftNode.{u, v} ν) =
      (D.adjWires ν).map (D.uliftWire.{u, v}).toEmbedding := by
  ext w
  rw [mem_adjWires_iff, Finset.mem_map]
  constructor
  · intro hw
    refine ⟨(D.uliftWire.{u, v}).symm w, ?_, by simp⟩
    exact (D.mem_adjWires_iff ν _).mpr hw
  · rintro ⟨w', hw', rfl⟩
    exact (D.mem_adjWires_iff ν w').mp hw'

private theorem ulift_localAmp (D : ZXDiagram.{u} n m) (ν : D.Node)
    (c : (D.ulift.{u, v}).Wire → ZMod 2) :
    (D.ulift.{u, v}).localAmp (D.uliftNode.{u, v} ν) c =
      D.localAmp ν (fun w ↦ c (D.uliftWire.{u, v} w)) := by
  let eN := D.uliftNode.{u, v}
  let eW := D.uliftWire.{u, v}
  have hadj : (D.ulift.{u, v}).adjWires (eN ν) = (D.adjWires ν).map eW.toEmbedding :=
    D.ulift_adjWires_map.{u, v} ν
  have hcard : ((D.ulift.{u, v}).adjWires (eN ν)).card = (D.adjWires ν).card := by
    rw [hadj, Finset.card_map]
  cases ht : D.nodeType ν with
  | Z =>
    have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .Z := ht
    rw [(D.ulift.{u, v}).localAmp_Z ht', D.localAmp_Z ht]
    have h0 : (∀ w ∈ (D.ulift.{u, v}).adjWires (eN ν), c w = 0) ↔
        ∀ w ∈ D.adjWires ν, c (eW w) = 0 := by
      rw [hadj]
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
    have h1 : (∀ w ∈ (D.ulift.{u, v}).adjWires (eN ν), c w = 1) ↔
        ∀ w ∈ D.adjWires ν, c (eW w) = 1 := by
      rw [hadj]
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
    have hph : (D.ulift.{u, v}).phase (eN ν) = D.phase ν := rfl
    rw [hph, ite_congr (propext h0) (fun _ ↦ rfl) (fun _ ↦ rfl),
      ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  | X =>
    have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .X := ht
    rw [(D.ulift.{u, v}).localAmp_X ht', D.localAmp_X ht, hcard]
    have hph : (D.ulift.{u, v}).phase (eN ν) = D.phase ν := rfl
    rw [hph]
    congr 4
    rw [hadj, Finset.sum_map]; rfl
  | H =>
    have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .H := ht
    obtain ⟨w₁, w₂, hne, hpair⟩ := D.exists_pair_adj_H ((D.isHGate_iff ν).mpr ht)
    have hpair' : (D.ulift.{u, v}).adjWires (eN ν) = {eW w₁, eW w₂} := by
      rw [hadj, hpair]; simp
    rw [(D.ulift.{u, v}).localAmp_H_pair ht' (eW.injective.ne hne) hpair',
      D.localAmp_H_pair ht hne hpair]

/-- Universe lifting preserves `eval`. -/
@[simp]
theorem eval_ulift (D : ZXDiagram.{u} n m) : (D.ulift.{u, v}).eval = D.eval := by
  ext y x
  rw [eval_apply, eval_apply]
  have hsc : (D.ulift.{u, v}).scalar = D.scalar := rfl
  rw [hsc]; congr 1
  let eW : ((D.ulift.{u, v}).Wire → ZMod 2) ≃ (D.Wire → ZMod 2) :=
    Equiv.arrowCongr (D.uliftWire.{u, v}).symm (Equiv.refl _)
  refine Fintype.sum_equiv eW _ _ fun c ↦ ?_
  have hprod : (∏ ν : (D.ulift.{u, v}).Node, (D.ulift.{u, v}).localAmp ν c) =
      ∏ ν : D.Node, D.localAmp ν (eW c) := by
    refine Fintype.prod_equiv (D.uliftNode.{u, v}).symm _ _ fun ν ↦ ?_
    have h := D.ulift_localAmp.{u, v} ((D.uliftNode.{u, v}).symm ν) c
    rw [Equiv.apply_symm_apply] at h
    have hfun : (fun w ↦ c (D.uliftWire.{u, v} w)) = eW c := funext fun w ↦ by
      simp [eW, Equiv.arrowCongr_apply]
    rwa [hfun] at h
  rw [hprod]
  rfl

/-- Universe lifting preserves `IsClifford`. -/
theorem isClifford_ulift_iff (D : ZXDiagram.{u} n m) :
    (D.ulift.{u, v}).IsClifford ↔ D.IsClifford := by
  rw [isClifford_iff, isClifford_iff]
  constructor
  · intro h ν hsp
    have hsp' : (D.ulift.{u, v}).IsSpider (D.uliftNode.{u, v} ν) :=
      ((D.ulift.{u, v}).isSpider_iff _).mpr ((D.isSpider_iff ν).mp hsp)
    exact h (D.uliftNode.{u, v} ν) hsp'
  · intro h ν hsp
    have hsp' : D.IsSpider ((D.uliftNode.{u, v}).symm ν) :=
      (D.isSpider_iff _).mpr (((D.ulift.{u, v}).isSpider_iff ν).mp hsp)
    exact h ((D.uliftNode.{u, v}).symm ν) hsp'

/-- Universe lifting preserves `boundaryWebSubspace`. -/
theorem boundaryWebSubspace_ulift (D : ZXDiagram.{u} n m) :
    (D.ulift.{u, v}).boundaryWebSubspace = D.boundaryWebSubspace := by
  let eN := D.uliftNode.{u, v}
  let eW := D.uliftWire.{u, v}
  ext s
  rw [mem_boundaryWebSubspace_iff, mem_boundaryWebSubspace_iff]
  constructor
  · rintro ⟨w, hweb, rfl⟩
    let w' : PauliOp D.Wire := PauliOp.ofLocalFactors 0 fun e ↦ w.symplecticVec (eW e)
    have hSV : ∀ e, w'.symplecticVec e = w.symplecticVec (eW e) := fun e ↦ by
      simp [w', PauliOp.symplecticVec_apply]
    have hX : ∀ e, w'.xVec e = w.xVec (eW e) := fun e ↦ by
      simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (hSV e)
    have hZ : ∀ e, w'.zVec e = w.zVec (eW e) := fun e ↦ by
      simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (hSV e)
    have hSame : ∀ ν e, D.hasSameSupport ν w' e ↔
        (D.ulift.{u, v}).hasSameSupport (eN ν) w (eW e) := fun ν e ↦ by
      cases ht : D.nodeType ν with
      | Z =>
        have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .Z := ht
        rw [D.hasSameSupport_Z ht, (D.ulift.{u, v}).hasSameSupport_Z ht',
          hasZSupport_iff_ne_zero, hasZSupport_iff_ne_zero, hZ]
      | X =>
        have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .X := ht
        rw [D.hasSameSupport_X ht, (D.ulift.{u, v}).hasSameSupport_X ht',
          hasXSupport_iff_ne_zero, hasXSupport_iff_ne_zero, hX]
      | H =>
        have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .H := ht
        rw [D.hasSameSupport_H ht, (D.ulift.{u, v}).hasSameSupport_H ht']
    have hOpp : ∀ ν e, D.hasOppSupport ν w' e ↔
        (D.ulift.{u, v}).hasOppSupport (eN ν) w (eW e) := fun ν e ↦ by
      cases ht : D.nodeType ν with
      | Z =>
        have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .Z := ht
        rw [D.hasOppSupport_Z ht, (D.ulift.{u, v}).hasOppSupport_Z ht',
          hasXSupport_iff_ne_zero, hasXSupport_iff_ne_zero, hX]
      | X =>
        have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .X := ht
        rw [D.hasOppSupport_X ht, (D.ulift.{u, v}).hasOppSupport_X ht',
          hasZSupport_iff_ne_zero, hasZSupport_iff_ne_zero, hZ]
      | H =>
        have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .H := ht
        rw [D.hasOppSupport_H ht, (D.ulift.{u, v}).hasOppSupport_H ht']
    refine ⟨w', ?_, ?_⟩
    · rw [isPauliWeb_iff_conds, condH_iff, condAllOrNothing_iff, condParity_iff,
        condClifford_iff] at hweb ⊢
      obtain ⟨hH, hA, hP, hC⟩ := hweb
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h e₁ e₂ hh hne hpair
        have hh' : (D.ulift.{u, v}).IsHGate (eN h) :=
          ((D.ulift.{u, v}).isHGate_iff _).mpr ((D.isHGate_iff h).mp hh)
        have hpair' : (D.ulift.{u, v}).adjWires (eN h) = {eW e₁, eW e₂} := by
          rw [show (D.ulift.{u, v}).adjWires (eN h) = (D.adjWires h).map eW.toEmbedding from
            D.ulift_adjWires_map.{u, v} h, hpair]; simp
        have := hH (eN h) (eW e₁) (eW e₂) hh' (eW.injective.ne hne) hpair'
        simpa [hX, hZ] using this
      · intro ν hsp
        have hsp' : (D.ulift.{u, v}).IsSpider (eN ν) :=
          ((D.ulift.{u, v}).isSpider_iff _).mpr ((D.isSpider_iff ν).mp hsp)
        have hA' := hA (eN ν) hsp'
        rw [show (D.ulift.{u, v}).adjWires (eN ν) = (D.adjWires ν).map eW.toEmbedding from
          D.ulift_adjWires_map.{u, v} ν] at hA'
        simpa only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, ← hOpp] using hA'
      · intro ν hsp
        have hsp' : (D.ulift.{u, v}).IsSpider (eN ν) :=
          ((D.ulift.{u, v}).isSpider_iff _).mpr ((D.isSpider_iff ν).mp hsp)
        have hP' := hP (eN ν) hsp'
        have hadj : (D.ulift.{u, v}).adjWires (eN ν) = (D.adjWires ν).map eW.toEmbedding :=
          D.ulift_adjWires_map.{u, v} ν
        rw [condParityAt_iff] at hP' ⊢
        have hcard : ((D.ulift.{u, v}).adjWires (eN ν)).filter
            (fun e ↦ (D.ulift.{u, v}).hasSameSupport (eN ν) w e) =
            ((D.adjWires ν).filter (fun e ↦ D.hasSameSupport ν w' e)).map eW.toEmbedding := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding, hadj]
          constructor
          · rintro ⟨⟨e', he', rfl⟩, hs⟩; exact ⟨e', ⟨he', (hSame ν e').mpr hs⟩, rfl⟩
          · rintro ⟨e', ⟨he', hs⟩, rfl⟩; exact ⟨⟨e', he', rfl⟩, (hSame ν e').mp hs⟩
        have hph : (D.ulift.{u, v}).phase (eN ν) = D.phase ν := rfl
        rw [hcard, Finset.card_map, hadj, hph] at hP'
        simpa only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, ← hOpp] using hP'
      · intro ν hsp hopp
        have hsp' : (D.ulift.{u, v}).IsSpider (eN ν) :=
          ((D.ulift.{u, v}).isSpider_iff _).mpr ((D.isSpider_iff ν).mp hsp)
        have hadj : (D.ulift.{u, v}).adjWires (eN ν) = (D.adjWires ν).map eW.toEmbedding :=
          D.ulift_adjWires_map.{u, v} ν
        rcases hopp with ⟨e, he, ho⟩
        exact hC (eN ν) hsp' ⟨eW e, by rw [hadj]; exact Finset.mem_map.mpr ⟨e, he, rfl⟩,
          (hOpp ν e).mp ho⟩
    · ext k
      · cases k with
        | inl i =>
          rw [boundarySymplectic_inl, boundarySymplectic_inl]
          exact congrArg Prod.fst (hSV (D.inputs i))
        | inr j =>
          rw [boundarySymplectic_inr, boundarySymplectic_inr]
          exact congrArg Prod.fst (hSV (D.outputs j))
      · cases k with
        | inl i =>
          rw [boundarySymplectic_inl, boundarySymplectic_inl]
          exact congrArg Prod.snd (hSV (D.inputs i))
        | inr j =>
          rw [boundarySymplectic_inr, boundarySymplectic_inr]
          exact congrArg Prod.snd (hSV (D.outputs j))
  · rintro ⟨w, hweb, rfl⟩
    let w' : PauliOp (D.ulift.{u, v}).Wire :=
      PauliOp.ofLocalFactors 0 fun e ↦ w.symplecticVec (eW.symm e)
    have hSV : ∀ e, w'.symplecticVec e = w.symplecticVec (eW.symm e) := fun e ↦ by
      simp [w', PauliOp.symplecticVec_apply]
    have hX : ∀ e, w'.xVec e = w.xVec (eW.symm e) := fun e ↦ by
      simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (hSV e)
    have hZ : ∀ e, w'.zVec e = w.zVec (eW.symm e) := fun e ↦ by
      simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (hSV e)
    have hSame : ∀ ν e, (D.ulift.{u, v}).hasSameSupport (eN ν) w' (eW e) ↔
        D.hasSameSupport ν w e := fun ν e ↦ by
      cases ht : D.nodeType ν with
      | Z =>
        have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .Z := ht
        rw [(D.ulift.{u, v}).hasSameSupport_Z ht', D.hasSameSupport_Z ht,
          hasZSupport_iff_ne_zero, hasZSupport_iff_ne_zero, hZ, Equiv.symm_apply_apply]
      | X =>
        have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .X := ht
        rw [(D.ulift.{u, v}).hasSameSupport_X ht', D.hasSameSupport_X ht,
          hasXSupport_iff_ne_zero, hasXSupport_iff_ne_zero, hX, Equiv.symm_apply_apply]
      | H =>
        have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .H := ht
        rw [(D.ulift.{u, v}).hasSameSupport_H ht', D.hasSameSupport_H ht]
    have hOpp : ∀ ν e, (D.ulift.{u, v}).hasOppSupport (eN ν) w' (eW e) ↔
        D.hasOppSupport ν w e := fun ν e ↦ by
      cases ht : D.nodeType ν with
      | Z =>
        have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .Z := ht
        rw [(D.ulift.{u, v}).hasOppSupport_Z ht', D.hasOppSupport_Z ht,
          hasXSupport_iff_ne_zero, hasXSupport_iff_ne_zero, hX, Equiv.symm_apply_apply]
      | X =>
        have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .X := ht
        rw [(D.ulift.{u, v}).hasOppSupport_X ht', D.hasOppSupport_X ht,
          hasZSupport_iff_ne_zero, hasZSupport_iff_ne_zero, hZ, Equiv.symm_apply_apply]
      | H =>
        have ht' : (D.ulift.{u, v}).nodeType (eN ν) = .H := ht
        rw [(D.ulift.{u, v}).hasOppSupport_H ht', D.hasOppSupport_H ht]
    refine ⟨w', ?_, ?_⟩
    · rw [isPauliWeb_iff_conds, condH_iff, condAllOrNothing_iff, condParity_iff,
        condClifford_iff] at hweb ⊢
      obtain ⟨hH, hA, hP, hC⟩ := hweb
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h e₁ e₂ hh hne hpair
        have hh' : D.IsHGate (eN.symm h) :=
          (D.isHGate_iff _).mpr (((D.ulift.{u, v}).isHGate_iff h).mp hh)
        have hadj : (D.ulift.{u, v}).adjWires (eN (eN.symm h)) =
            (D.adjWires (eN.symm h)).map eW.toEmbedding :=
          D.ulift_adjWires_map.{u, v} (eN.symm h)
        have hpair' : D.adjWires (eN.symm h) = {eW.symm e₁, eW.symm e₂} := by
          ext e
          have hmem := Finset.ext_iff.mp hpair (eW e)
          rw [← eN.apply_symm_apply h, hadj] at hmem
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
            exists_eq_right, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rw [hmem]
          constructor
          · rintro (h1 | h2)
            · left; rw [← h1, Equiv.symm_apply_apply]
            · right; rw [← h2, Equiv.symm_apply_apply]
          · rintro (rfl | rfl) <;> simp
        have := hH (eN.symm h) (eW.symm e₁) (eW.symm e₂) hh' (eW.symm.injective.ne hne) hpair'
        simpa [hX, hZ] using this
      · intro ν hsp
        have hsp' : D.IsSpider (eN.symm ν) :=
          (D.isSpider_iff _).mpr (((D.ulift.{u, v}).isSpider_iff ν).mp hsp)
        have hA' := hA (eN.symm ν) hsp'
        have hadj : (D.ulift.{u, v}).adjWires (eN (eN.symm ν)) =
            (D.adjWires (eN.symm ν)).map eW.toEmbedding :=
          D.ulift_adjWires_map.{u, v} (eN.symm ν)
        rw [← eN.apply_symm_apply ν, hadj]
        simpa only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, hOpp] using hA'
      · intro ν hsp
        have hsp' : D.IsSpider (eN.symm ν) :=
          (D.isSpider_iff _).mpr (((D.ulift.{u, v}).isSpider_iff ν).mp hsp)
        have hP' := hP (eN.symm ν) hsp'
        have hadj : (D.ulift.{u, v}).adjWires (eN (eN.symm ν)) =
            (D.adjWires (eN.symm ν)).map eW.toEmbedding :=
          D.ulift_adjWires_map.{u, v} (eN.symm ν)
        rw [← eN.apply_symm_apply ν, condParityAt_iff]
        rw [condParityAt_iff] at hP'
        have hcard : ((D.ulift.{u, v}).adjWires (eN (eN.symm ν))).filter
            (fun e ↦ (D.ulift.{u, v}).hasSameSupport (eN (eN.symm ν)) w' e) =
            ((D.adjWires (eN.symm ν)).filter (fun e ↦ D.hasSameSupport (eN.symm ν) w e)).map
              eW.toEmbedding := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding, hadj]
          constructor
          · rintro ⟨⟨e', he', rfl⟩, hs⟩; exact ⟨e', ⟨he', (hSame _ e').mp hs⟩, rfl⟩
          · rintro ⟨e', ⟨he', hs⟩, rfl⟩; exact ⟨⟨e', he', rfl⟩, (hSame _ e').mpr hs⟩
        have hph : (D.ulift.{u, v}).phase (eN (eN.symm ν)) = D.phase (eN.symm ν) := rfl
        rw [hcard, Finset.card_map, hadj, hph]
        simpa only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, hOpp] using hP'
      · intro ν hsp hopp
        have hsp' : D.IsSpider (eN.symm ν) :=
          (D.isSpider_iff _).mpr (((D.ulift.{u, v}).isSpider_iff ν).mp hsp)
        have hadj : (D.ulift.{u, v}).adjWires (eN (eN.symm ν)) =
            (D.adjWires (eN.symm ν)).map eW.toEmbedding :=
          D.ulift_adjWires_map.{u, v} (eN.symm ν)
        rcases hopp with ⟨e, he, ho⟩
        rw [← eN.apply_symm_apply ν, hadj] at he
        obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
        rw [← eN.apply_symm_apply ν] at ho
        exact hC (eN.symm ν) hsp' ⟨e', he', (hOpp _ e').mp ho⟩
    · ext k
      · cases k with
        | inl i =>
          rw [boundarySymplectic_inl, boundarySymplectic_inl]
          exact congrArg Prod.fst (hSV (eW (D.inputs i)))
        | inr j =>
          rw [boundarySymplectic_inr, boundarySymplectic_inr]
          exact congrArg Prod.fst (hSV (eW (D.outputs j)))
      · cases k with
        | inl i =>
          rw [boundarySymplectic_inl, boundarySymplectic_inl]
          exact congrArg Prod.snd (hSV (eW (D.inputs i)))
        | inr j =>
          rw [boundarySymplectic_inr, boundarySymplectic_inr]
          exact congrArg Prod.snd (hSV (eW (D.outputs j)))

/-- Transport a Pauli operator forward along a diagram isomorphism. -/
def DiagramIso.mapPauli {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂)
    (w : PauliOp D₁.Wire) : PauliOp D₂.Wire :=
  PauliOp.ofLocalFactors 0 fun wire ↦ w.symplecticVec (e.wireEquiv.symm wire)

/-- Symplectic vector of `e.mapPauli w`. -/
theorem DiagramIso.mapPauli_symplecticVec {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂)
    (w : PauliOp D₁.Wire) (wire : D₂.Wire) :
    (e.mapPauli w).symplecticVec wire = w.symplecticVec (e.wireEquiv.symm wire) := by
  simp [mapPauli, PauliOp.symplecticVec_apply]

/-- `x`-component of `e.mapPauli w`. -/
theorem DiagramIso.mapPauli_xVec {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂)
    (w : PauliOp D₁.Wire) (wire : D₂.Wire) :
    (e.mapPauli w).xVec wire = w.xVec (e.wireEquiv.symm wire) := by
  simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (e.mapPauli_symplecticVec w wire)

/-- `z`-component of `e.mapPauli w`. -/
theorem DiagramIso.mapPauli_zVec {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂)
    (w : PauliOp D₁.Wire) (wire : D₂.Wire) :
    (e.mapPauli w).zVec wire = w.zVec (e.wireEquiv.symm wire) := by
  simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (e.mapPauli_symplecticVec w wire)

private theorem DiagramIso.hasSameSupport_iff {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂)
    (w : PauliOp D₁.Wire) (ν : D₁.Node) (wire : D₁.Wire) :
    D₂.hasSameSupport (e.nodeEquiv ν) (e.mapPauli w) (e.wireEquiv wire) ↔
      D₁.hasSameSupport ν w wire := by
  cases ht : D₁.nodeType ν with
  | Z =>
    have ht2 : D₂.nodeType (e.nodeEquiv ν) = .Z := (e.nodeType_eq ν).trans ht
    rw [D₂.hasSameSupport_Z ht2, D₁.hasSameSupport_Z ht, hasZSupport_iff_ne_zero,
      hasZSupport_iff_ne_zero, e.mapPauli_zVec, Equiv.symm_apply_apply]
  | X =>
    have ht2 : D₂.nodeType (e.nodeEquiv ν) = .X := (e.nodeType_eq ν).trans ht
    rw [D₂.hasSameSupport_X ht2, D₁.hasSameSupport_X ht, hasXSupport_iff_ne_zero,
      hasXSupport_iff_ne_zero, e.mapPauli_xVec, Equiv.symm_apply_apply]
  | H =>
    have ht2 : D₂.nodeType (e.nodeEquiv ν) = .H := (e.nodeType_eq ν).trans ht
    rw [D₂.hasSameSupport_H ht2, D₁.hasSameSupport_H ht]

private theorem DiagramIso.hasOppSupport_iff {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂)
    (w : PauliOp D₁.Wire) (ν : D₁.Node) (wire : D₁.Wire) :
    D₂.hasOppSupport (e.nodeEquiv ν) (e.mapPauli w) (e.wireEquiv wire) ↔
      D₁.hasOppSupport ν w wire := by
  cases ht : D₁.nodeType ν with
  | Z =>
    have ht2 : D₂.nodeType (e.nodeEquiv ν) = .Z := (e.nodeType_eq ν).trans ht
    rw [D₂.hasOppSupport_Z ht2, D₁.hasOppSupport_Z ht, hasXSupport_iff_ne_zero,
      hasXSupport_iff_ne_zero, e.mapPauli_xVec, Equiv.symm_apply_apply]
  | X =>
    have ht2 : D₂.nodeType (e.nodeEquiv ν) = .X := (e.nodeType_eq ν).trans ht
    rw [D₂.hasOppSupport_X ht2, D₁.hasOppSupport_X ht, hasZSupport_iff_ne_zero,
      hasZSupport_iff_ne_zero, e.mapPauli_zVec, Equiv.symm_apply_apply]
  | H =>
    have ht2 : D₂.nodeType (e.nodeEquiv ν) = .H := (e.nodeType_eq ν).trans ht
    rw [D₂.hasOppSupport_H ht2, D₁.hasOppSupport_H ht]

private theorem DiagramIso.adjWires_map {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂)
    (ν : D₁.Node) :
    D₂.adjWires (e.nodeEquiv ν) = (D₁.adjWires ν).map e.wireEquiv.toEmbedding := by
  ext wire
  rw [mem_adjWires_iff, Finset.mem_map]
  constructor
  · intro hw
    refine ⟨e.wireEquiv.symm wire, ?_, by simp⟩
    rw [mem_adjWires_iff]
    exact (e.adj_iff ν (e.wireEquiv.symm wire)).mpr (by simpa using hw)
  · rintro ⟨w', hw', rfl⟩
    exact (e.adj_iff ν w').mp ((D₁.mem_adjWires_iff ν w').mp hw')

/-- Diagram isomorphisms preserve `IsPauliSemiweb`. -/
theorem DiagramIso.mapPauli_isPauliSemiweb {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂)
    {w : PauliOp D₁.Wire} (hsw : D₁.IsPauliSemiweb w) :
    D₂.IsPauliSemiweb (e.mapPauli w) := by
  rw [isPauliSemiweb_iff_conds, condH_iff, condAllOrNothing_iff] at hsw ⊢
  obtain ⟨hH, hA⟩ := hsw
  refine ⟨?_, ?_⟩
  · intro h w₁ w₂ hh hne hpair
    have hD1 : D₁.IsHGate (e.nodeEquiv.symm h) := by
      rw [isHGate_iff, ← e.nodeType_eq (e.nodeEquiv.symm h), Equiv.apply_symm_apply]
      exact (D₂.isHGate_iff h).mp hh
    have hpair1 : D₁.adjWires (e.nodeEquiv.symm h) =
        {e.wireEquiv.symm w₁, e.wireEquiv.symm w₂} := by
      ext wire
      have hmem := Finset.ext_iff.mp hpair (e.wireEquiv wire)
      rw [← e.nodeEquiv.apply_symm_apply h, e.adjWires_map] at hmem
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq,
        exists_eq_right, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rw [hmem]
      constructor
      · rintro (h1 | h2)
        · left; rw [← h1, Equiv.symm_apply_apply]
        · right; rw [← h2, Equiv.symm_apply_apply]
      · rintro (rfl | rfl) <;> simp
    have h1 := hH _ _ _ hD1 (e.wireEquiv.symm.injective.ne hne) hpair1
    simpa [e.mapPauli_xVec, e.mapPauli_zVec] using h1
  · intro ν hsp
    have hsp1 : D₁.IsSpider (e.nodeEquiv.symm ν) := by
      rw [isSpider_iff, ← e.nodeType_eq (e.nodeEquiv.symm ν), Equiv.apply_symm_apply]
      exact (D₂.isSpider_iff ν).mp hsp
    have h1 := hA _ hsp1
    rw [← Equiv.apply_symm_apply e.nodeEquiv ν, e.adjWires_map]
    simpa only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, e.hasOppSupport_iff] using h1

/-- Diagram isomorphisms preserve `CondParityAt`. -/
theorem DiagramIso.mapPauli_condParityAt_iff {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂)
    (ν : D₁.Node) (w : PauliOp D₁.Wire) :
    D₂.CondParityAt (e.nodeEquiv ν) (e.mapPauli w) ↔ D₁.CondParityAt ν w := by
  have hadj := e.adjWires_map ν
  have hcard : ((D₂.adjWires (e.nodeEquiv ν)).filter
      (fun wire ↦ D₂.hasSameSupport (e.nodeEquiv ν) (e.mapPauli w) wire)) =
      ((D₁.adjWires ν).filter (fun wire ↦ D₁.hasSameSupport ν w wire)).map
        e.wireEquiv.toEmbedding := by
    ext wire
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding, hadj]
    constructor
    · rintro ⟨⟨w', hw', rfl⟩, hs⟩; exact ⟨w', ⟨hw', (e.hasSameSupport_iff w ν w').mp hs⟩, rfl⟩
    · rintro ⟨w', ⟨hw', hs⟩, rfl⟩; exact ⟨⟨w', hw', rfl⟩, (e.hasSameSupport_iff w ν w').mpr hs⟩
  rw [condParityAt_iff, condParityAt_iff, hcard, Finset.card_map, e.phase_eq ν, hadj]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, e.hasOppSupport_iff]

/-- Diagram isomorphisms preserve `HasDefect`. -/
theorem DiagramIso.mapPauli_hasDefect_iff {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂)
    {w : PauliOp D₁.Wire} (hsw : D₁.IsPauliSemiweb w) (ν : D₁.Node) :
    D₂.HasDefect (e.mapPauli w) (e.nodeEquiv ν) ↔ D₁.HasDefect w ν := by
  have hsw2 := e.mapPauli_isPauliSemiweb hsw
  rcases D₁.isSpider_or_isHGate ν with hsp | hh
  · have hsp2 : D₂.IsSpider (e.nodeEquiv ν) := by
      rw [isSpider_iff, e.nodeType_eq ν]; exact (D₁.isSpider_iff ν).mp hsp
    rw [D₂.hasDefect_iff_of_semiweb hsw2 hsp2, D₁.hasDefect_iff_of_semiweb hsw hsp,
      e.mapPauli_condParityAt_iff ν w, e.adjWires_map ν, e.phase_eq ν]
    simp only [Finset.map_nonempty, Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, e.hasOppSupport_iff]
  · have hh2 : D₂.IsHGate (e.nodeEquiv ν) := by
      rw [isHGate_iff, e.nodeType_eq ν]; exact (D₁.isHGate_iff ν).mp hh
    simp [D₂.not_hasDefect_H_of_semiweb hsw2 hh2, D₁.not_hasDefect_H_of_semiweb hsw hh]

/-- Diagram isomorphisms preserve `HasPiDefect`. -/
theorem DiagramIso.mapPauli_hasPiDefect_iff {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂)
    {w : PauliOp D₁.Wire} (hsw : D₁.IsPauliSemiweb w) {ν : D₁.Node} (hsp : D₁.IsSpider ν) :
    D₂.HasPiDefect (e.mapPauli w) (e.nodeEquiv ν) ↔ D₁.HasPiDefect w ν := by
  have hsw2 := e.mapPauli_isPauliSemiweb hsw
  have hsp2 : D₂.IsSpider (e.nodeEquiv ν) := by
    rw [isSpider_iff, e.nodeType_eq]; exact (D₁.isSpider_iff ν).mp hsp
  rw [D₂.hasPiDefect_iff_of_semiweb hsw2 hsp2, D₁.hasPiDefect_iff_of_semiweb hsw hsp,
    e.mapPauli_condParityAt_iff ν w, e.adjWires_map ν, e.phase_eq ν]
  simp only [Finset.map_nonempty, Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, e.hasOppSupport_iff]

/-- Diagram isomorphism preserves `HasZXFlow` forward. -/
theorem DiagramIso.hasZXFlow_mp {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂)
    (h : D₁.HasZXFlow) : D₂.HasZXFlow := by
  rw [hasZXFlow_iff] at h ⊢
  obtain ⟨F⟩ := h
  have hnc_iff : ∀ ν : D₂.Node,
      D₂.IsNonCliffordSpider ν ↔ D₁.IsNonCliffordSpider (e.nodeEquiv.symm ν) := by
    intro ν
    rw [isNonCliffordSpider_iff, isNonCliffordSpider_iff, isSpider_iff, isSpider_iff]
    have hnt := e.nodeType_eq (e.nodeEquiv.symm ν)
    have hph := e.phase_eq (e.nodeEquiv.symm ν)
    simp only [Equiv.apply_symm_apply] at hnt hph
    rw [hnt, hph]
  refine ⟨{
    le := fun a b ↦ F.le (e.nodeEquiv.symm a) (e.nodeEquiv.symm b)
    le_refl := fun ν hnc ↦ F.le_refl _ ((hnc_iff ν).mp hnc)
    le_trans := fun a b c ha hb hc ↦
      F.le_trans _ _ _ ((hnc_iff a).mp ha) ((hnc_iff b).mp hb) ((hnc_iff c).mp hc)
    le_antisymm := fun a b ha hb h1 h2 ↦
      e.nodeEquiv.symm.injective
        (F.le_antisymm _ _ ((hnc_iff a).mp ha) ((hnc_iff b).mp hb) h1 h2)
    lZ := fun i ↦ e.mapPauli (F.lZ i)
    lX := fun i ↦ e.mapPauli (F.lX i)
    flow := fun ν ↦ e.mapPauli (F.flow (e.nodeEquiv.symm ν))
    lZ_semiweb := fun i ↦ e.mapPauli_isPauliSemiweb (F.lZ_semiweb i)
    lZ_input := fun i ↦ (D₂.isInputZ_iff i _).mpr fun i' ↦ by
      rw [e.mapPauli_symplecticVec, ← e.inputs_eq i', Equiv.symm_apply_apply]
      exact (D₁.isInputZ_iff i _).mp (F.lZ_input i) i'
    lZ_defects := fun i ν hdef ↦ by
      rw [← Equiv.apply_symm_apply e.nodeEquiv ν] at hdef
      rw [e.mapPauli_hasDefect_iff (F.lZ_semiweb i)] at hdef
      exact (hnc_iff ν).mpr (F.lZ_defects i _ hdef)
    lX_semiweb := fun i ↦ e.mapPauli_isPauliSemiweb (F.lX_semiweb i)
    lX_input := fun i ↦ (D₂.isInputX_iff i _).mpr fun i' ↦ by
      rw [e.mapPauli_symplecticVec, ← e.inputs_eq i', Equiv.symm_apply_apply]
      exact (D₁.isInputX_iff i _).mp (F.lX_input i) i'
    lX_defects := fun i ν hdef ↦ by
      rw [← Equiv.apply_symm_apply e.nodeEquiv ν] at hdef
      rw [e.mapPauli_hasDefect_iff (F.lX_semiweb i)] at hdef
      exact (hnc_iff ν).mpr (F.lX_defects i _ hdef)
    flow_semiweb := fun ν hnc ↦
      e.mapPauli_isPauliSemiweb (F.flow_semiweb _ ((hnc_iff ν).mp hnc))
    flow_noInput := fun ν hnc ↦ (D₂.noInputSupport_iff _).mpr fun i ↦ by
      rw [e.mapPauli_symplecticVec, ← e.inputs_eq i, Equiv.symm_apply_apply]
      exact (D₁.noInputSupport_iff _).mp (F.flow_noInput _ ((hnc_iff ν).mp hnc)) i
    flow_piDefect := fun ν hnc ↦ by
      have hnc1 := (hnc_iff ν).mp hnc
      have hsp1 := ((D₁.isNonCliffordSpider_iff _).mp hnc1).1
      have hpi := (e.mapPauli_hasPiDefect_iff (F.flow_semiweb _ hnc1) hsp1).mpr
        (F.flow_piDefect _ hnc1)
      rwa [Equiv.apply_symm_apply] at hpi
    flow_defects := fun ν hnc ν' hdef ↦ by
      have hnc1 := (hnc_iff ν).mp hnc
      rw [← Equiv.apply_symm_apply e.nodeEquiv ν'] at hdef
      rw [e.mapPauli_hasDefect_iff (F.flow_semiweb _ hnc1)] at hdef
      obtain ⟨hnc1', hle⟩ := F.flow_defects _ hnc1 _ hdef
      exact ⟨(hnc_iff ν').mpr hnc1', hle⟩
  }⟩

/-- Diagram isomorphism preserves `HasZXFlow` in both directions. -/
theorem DiagramIso.hasZXFlow_iff {D₁ D₂ : ZXDiagram.{u} n m} (e : DiagramIso D₁ D₂) :
    D₁.HasZXFlow ↔ D₂.HasZXFlow :=
  ⟨e.hasZXFlow_mp, e.symm.hasZXFlow_mp⟩

/-! ### 3. Unified spider colour, scalar diagrams, and rules `(id)`, `(s1)`, `(s2)`, `(h)` -/

/-- Binary spider colour (`Z` or `X`), enabling uniform statements of colour-dual ZX rules. -/
inductive SpiderColor : Type
  | Z
  | X
  deriving DecidableEq, Repr

/-- Convert `SpiderColor` into `NodeType`. -/
@[expose]
def SpiderColor.toNodeType : SpiderColor → NodeType
  | .Z => .Z
  | .X => .X

/-- Opposite spider colour (`Z ↔ X`). -/
@[expose]
def SpiderColor.flip : SpiderColor → SpiderColor
  | .Z => .X
  | .X => .Z

/-- Flipping `.Z` gives `.X`. -/
@[simp]
theorem SpiderColor.flip_Z : SpiderColor.Z.flip = .X := rfl

/-- Flipping `.X` gives `.Z`. -/
@[simp]
theorem SpiderColor.flip_X : SpiderColor.X.flip = .Z := rfl

@[simp]
theorem SpiderColor.flip_flip (c : SpiderColor) : c.flip.flip = c := by
  cases c <;> rfl

/-- Single spider diagram of colour `col` with `p` inputs, `q` outputs, and phase `α`. -/
@[expose]
def spiderDiagram (col : SpiderColor) (p q : ℕ) (α : ℝ) : ZXDiagram.{0} p q where
  Node := Unit
  Wire := Fin p ⊕ Fin q
  adj _ _ := True
  nodeType _ := col.toNodeType
  phase _ := α
  inputs := ⟨Sum.inl, Sum.inl_injective⟩
  outputs := ⟨Sum.inr, Sum.inr_injective⟩
  scalar := 1
  phase_H _ h := by cases col <;> cases h
  card_adj_H _ h := by cases col <;> cases h
  wire_endpoints w := by cases w <;> simp

/-- `spiderDiagram .Z` is definitionally `zSpiderDiagram`. -/
theorem spiderDiagram_Z (p q : ℕ) (α : ℝ) :
    spiderDiagram .Z p q α = zSpiderDiagram p q α := rfl

/-- `spiderDiagram .X` is definitionally `xSpiderDiagram`. -/
theorem spiderDiagram_X (p q : ℕ) (α : ℝ) :
    spiderDiagram .X p q α = xSpiderDiagram p q α := rfl

/-- A single spider diagram is Clifford iff its phase is Clifford. -/
theorem isClifford_spiderDiagram_iff (col : SpiderColor) (p q : ℕ) (α : ℝ) :
    (spiderDiagram col p q α).IsClifford ↔ IsCliffordPhase α := by
  cases col
  · exact isClifford_zSpiderDiagram_iff p q α
  · exact isClifford_xSpiderDiagram_iff p q α

/-- The empty `0 → 0` diagram carrying scalar `c : ℂ`. -/
@[expose]
def emptyDiagram (c : ℂ) : ZXDiagram.{0} 0 0 where
  Node := Empty
  Wire := Empty
  adj e _ := e.elim
  decAdj e _ := e.elim
  nodeType e := e.elim
  phase e := e.elim
  inputs := ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  outputs := ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  scalar := c
  phase_H e := e.elim
  card_adj_H e := e.elim
  wire_endpoints e := e.elim

/-- Semantics of `emptyDiagram c`: the `1 × 1` matrix with entry `c`. -/
theorem eval_emptyDiagram (c : ℂ) (y x : Fin 0 → ZMod 2) :
    (emptyDiagram c).eval y x = c := by
  rw [eval_apply]
  have hsc : (emptyDiagram c).scalar = c := rfl
  rw [hsc]
  let f₀ : (emptyDiagram c).Wire → ZMod 2 := Empty.elim
  rw [Fintype.sum_eq_single f₀]
  · have hIO : (∀ i : Fin 0, f₀ ((emptyDiagram c).inputs i) = x i) ∧
        (∀ j : Fin 0, f₀ ((emptyDiagram c).outputs j) = y j) :=
      ⟨fun i ↦ i.elim0, fun j ↦ j.elim0⟩
    rw [ite_eq_left hIO]
    have hprod : (∏ ν : (emptyDiagram c).Node, (emptyDiagram c).localAmp ν f₀) = 1 :=
      Finset.prod_empty
    rw [hprod, mul_one]
  · intro f hf
    exact (hf (funext fun e ↦ e.elim)).elim

theorem isClifford_emptyDiagram (c : ℂ) : (emptyDiagram c).IsClifford := by
  rw [isClifford_iff]; intro ν; exact ν.elim

theorem eval_emptyDiagram_ne_zero {c : ℂ} (hc : c ≠ 0) : (emptyDiagram c).eval ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h (fun i ↦ i.elim0)) (fun i ↦ i.elim0)
  rw [eval_emptyDiagram] at h00
  exact hc h00

theorem eval_hGateDiagram_ne_zero : hGateDiagram.eval ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h (fun _ ↦ 0)) (fun _ ↦ 0)
  rw [eval_hGateDiagram] at h00
  simp at h00

theorem eval_idDiagram_ne_zero (k : ℕ) : (idDiagram k).eval ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h (fun _ ↦ 0)) (fun _ ↦ 0)
  rw [eval_idDiagram] at h00
  simp at h00

/-- Exact semantics of identity rule `(id)`: a `0`-phase 2-legged spider equals `idDiagram 1`. -/
theorem eval_spider_id (col : SpiderColor) :
    (spiderDiagram col 1 1 0).eval = (idDiagram 1).eval := by
  ext y x
  rw [eval_idDiagram, Matrix.one_apply]
  have hyx : y = x ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  simp only [hyx]
  cases col with
  | Z =>
    rw [spiderDiagram_Z, eval_zSpiderDiagram]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Fin.forall_fin_one]
    generalize x 0 = a; generalize y 0 = b
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num
  | X =>
    rw [spiderDiagram_X, eval_xSpiderDiagram]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Fin.sum_univ_one]
    rw [show 1 + 1 = 2 from rfl, inv_sqrt_two_sq]
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    have h11 : ((1 : ZMod 2) + 1).val = 0 := rfl
    generalize x 0 = a; generalize y 0 = b
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp only [zero_add, add_zero, ZMod.val_zero, hval1, h11, pow_zero, pow_one, ↓reduceIte,
        (by decide : (0 : ZMod 2) ≠ 1), (by decide : (1 : ZMod 2) ≠ 0)] <;> norm_num

/-- Exact semantics of scalar rule `(s1)`: a `0`-legged `0`-phase spider equals scalar `2`. -/
theorem eval_spider_s1 (col : SpiderColor) :
    (spiderDiagram col 0 0 0).eval = (emptyDiagram 2).eval := by
  ext y x
  rw [eval_emptyDiagram]
  cases col with
  | Z => rw [spiderDiagram_Z, eval_zSpiderDiagram]; simp; norm_num
  | X => rw [spiderDiagram_X, eval_xSpiderDiagram]; simp; norm_num

/-- Two Hadamard gates in series (`H — H`). -/
@[expose]
def hCancelDiagram : ZXDiagram.{0} 1 1 where
  Node := Fin 2
  Wire := Fin 3
  adj ν w := (ν = 0 ∧ (w = 0 ∨ w = 1)) ∨ (ν = 1 ∧ (w = 1 ∨ w = 2))
  nodeType _ := .H
  phase _ := 0
  inputs := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
  outputs := ⟨fun _ ↦ 2, fun a b _ ↦ Subsingleton.elim a b⟩
  scalar := 1
  phase_H _ _ := rfl
  card_adj_H ν _ := by fin_cases ν <;> decide
  wire_endpoints w := by fin_cases w <;> decide

theorem isClifford_hCancelDiagram : hCancelDiagram.IsClifford := by
  rw [isClifford_iff]; intro ν hsp
  exact ((hCancelDiagram.isSpider_iff ν).mp hsp).elim (by intro h; cases h) (by intro h; cases h)

/-- Exact semantics of `H — H = id`. -/
theorem eval_hCancelDiagram : hCancelDiagram.eval = (idDiagram 1).eval := by
  ext y x
  rw [eval_idDiagram, Matrix.one_apply, eval_apply]
  have hsc : hCancelDiagram.scalar = 1 := rfl
  rw [hsc, one_mul]
  let mkC (a : ZMod 2) : hCancelDiagram.Wire → ZMod 2 := fun (w : Fin 3) ↦ match w with
    | 0 => x 0 | 1 => a | 2 => y 0
  let ν0 : hCancelDiagram.Node := (0 : Fin 2)
  let ν1 : hCancelDiagram.Node := (1 : Fin 2)
  let w0 : hCancelDiagram.Wire := (0 : Fin 3)
  let w1 : hCancelDiagram.Wire := (1 : Fin 3)
  let w2 : hCancelDiagram.Wire := (2 : Fin 3)
  have hsum : (∑ c : hCancelDiagram.Wire → ZMod 2,
      if (∀ i : Fin 1, c (hCancelDiagram.inputs i) = x i) ∧
          (∀ j : Fin 1, c (hCancelDiagram.outputs j) = y j) then
        ∏ ν : hCancelDiagram.Node, hCancelDiagram.localAmp ν c else 0) =
      ∑ a : ZMod 2, hCancelDiagram.localAmp ν0 (mkC a) * hCancelDiagram.localAmp ν1 (mkC a) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun c _ ↦ c w1) (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
        obtain ⟨hI₁, hO₁⟩ := (Finset.mem_filter.mp hc₁).2
        obtain ⟨hI₂, hO₂⟩ := (Finset.mem_filter.mp hc₂).2
        funext (w : Fin 3); fin_cases w
        · exact (hI₁ 0).trans (hI₂ 0).symm
        · exact hEq
        · exact (hO₁ 0).trans (hO₂ 0).symm)
      (fun a _ ↦ ⟨mkC a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun i ↦ by fin_cases i; rfl, fun j ↦ by fin_cases j; rfl⟩⟩, rfl⟩)
      (fun c hc ↦ by
        obtain ⟨hI, hO⟩ := (Finset.mem_filter.mp hc).2
        have hEq : c = mkC (c w1) := by
          funext (w : Fin 3); fin_cases w
          · exact hI 0
          · rfl
          · exact hO 0
        rw [hEq]
        exact Fin.prod_univ_two fun ν : Fin 2 ↦ hCancelDiagram.localAmp ν (mkC (c w1)))
  rw [hsum]
  have hp0 : hCancelDiagram.adjWires ν0 = {w0, w1} := by
    ext w; rw [mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]; rcases w with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp [hCancelDiagram, ν0, w0, w1, Fin.ext_iff]
  have hp1 : hCancelDiagram.adjWires ν1 = {w1, w2} := by
    ext w; rw [mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]; rcases w with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp [hCancelDiagram, ν1, w1, w2, Fin.ext_iff]
  have hne01 : w0 ≠ w1 := show (0 : Fin 3) ≠ 1 by decide
  have hne12 : w1 ≠ w2 := show (1 : Fin 3) ≠ 2 by decide
  have hterm : ∀ a : ZMod 2,
      hCancelDiagram.localAmp ν0 (mkC a) * hCancelDiagram.localAmp ν1 (mkC a) =
        (2 : ℂ)⁻¹ * (-1 : ℂ) ^ ((x 0 + y 0) * a).val := by
    intro a
    rw [hCancelDiagram.localAmp_H_pair (h := ν0) rfl hne01 hp0 (mkC a),
      hCancelDiagram.localAmp_H_pair (h := ν1) rfl hne12 hp1 (mkC a)]
    calc _ = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
          ((-1 : ℂ) ^ (x 0 * a).val * (-1 : ℂ) ^ (a * y 0).val) := by ring
      _ = _ := by
        rw [inv_sqrt_two_mul_self, ← neg_one_pow_zmod2_add]
        congr 3; ring
  simp_rw [hterm]
  have h01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h01, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have hyx : y = x ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  simp only [hyx]
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : ((1 : ZMod 2) + 1) = 0 := rfl
  generalize x 0 = a; generalize y 0 = b
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp only [zero_add, add_zero, h11, mul_zero, mul_one, ZMod.val_zero, hval1, pow_zero,
      pow_one, ↓reduceIte, (by decide : (0 : ZMod 2) ≠ 1), (by decide : (1 : ZMod 2) ≠ 0)] <;>
    norm_num

/-- Euler decomposition of Hadamard: `e^{-iπ/4} col(π/2) — col.flip(π/2) — col(π/2)`. -/
@[expose]
noncomputable def hEulerDiagram (col : SpiderColor) : ZXDiagram.{0} 1 1 where
  Node := Fin 3
  Wire := Fin 4
  adj ν w :=
    (ν = 0 ∧ (w = 0 ∨ w = 1)) ∨ (ν = 1 ∧ (w = 1 ∨ w = 2)) ∨ (ν = 2 ∧ (w = 2 ∨ w = 3))
  nodeType ν := match ν with | 0 => col.toNodeType | 1 => col.flip.toNodeType | 2 => col.toNodeType
  phase _ := Real.pi / 2
  inputs := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
  outputs := ⟨fun _ ↦ 3, fun a b _ ↦ Subsingleton.elim a b⟩
  scalar := Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
  phase_H ν h := by fin_cases ν <;> cases col <;> cases h
  card_adj_H ν h := by fin_cases ν <;> cases col <;> cases h
  wire_endpoints w := by fin_cases w <;> decide

theorem isClifford_hEulerDiagram (col : SpiderColor) : (hEulerDiagram col).IsClifford := by
  rw [isClifford_iff]; intro ν _
  rw [isCliffordPhase_iff]; exact Or.inr isOddHalfPiMultiple_pi_div_two

private theorem exp_I_pi_div_two :
    Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [mul_comm, Complex.exp_mul_I]
  have hcos : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  rw [hcos, hsin]; simp

/-- Exact semantics of the Hadamard Euler decomposition `(h)`. -/
theorem eval_hEulerDiagram (col : SpiderColor) :
    (hEulerDiagram col).eval = hGateDiagram.eval := by
  ext y x
  rw [eval_hGateDiagram, eval_apply]
  have hsc : (hEulerDiagram col).scalar =
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := rfl
  rw [hsc]
  let mkC (a b : ZMod 2) : (hEulerDiagram col).Wire → ZMod 2 := fun (w : Fin 4) ↦ match w with
    | 0 => x 0 | 1 => a | 2 => b | 3 => y 0
  let ν0 : (hEulerDiagram col).Node := (0 : Fin 3)
  let ν1 : (hEulerDiagram col).Node := (1 : Fin 3)
  let ν2 : (hEulerDiagram col).Node := (2 : Fin 3)
  let w0 : (hEulerDiagram col).Wire := (0 : Fin 4)
  let w1 : (hEulerDiagram col).Wire := (1 : Fin 4)
  let w2 : (hEulerDiagram col).Wire := (2 : Fin 4)
  let w3 : (hEulerDiagram col).Wire := (3 : Fin 4)
  have hsum : (∑ c : (hEulerDiagram col).Wire → ZMod 2,
      if (∀ i : Fin 1, c ((hEulerDiagram col).inputs i) = x i) ∧
          (∀ j : Fin 1, c ((hEulerDiagram col).outputs j) = y j) then
        ∏ ν : (hEulerDiagram col).Node, (hEulerDiagram col).localAmp ν c else 0) =
      ∑ ab : ZMod 2 × ZMod 2,
        (hEulerDiagram col).localAmp ν0 (mkC ab.1 ab.2) *
          (hEulerDiagram col).localAmp ν1 (mkC ab.1 ab.2) *
          (hEulerDiagram col).localAmp ν2 (mkC ab.1 ab.2) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun c _ ↦ (c w1, c w2)) (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
        obtain ⟨hI₁, hO₁⟩ := (Finset.mem_filter.mp hc₁).2
        obtain ⟨hI₂, hO₂⟩ := (Finset.mem_filter.mp hc₂).2
        funext (w : Fin 4); fin_cases w
        · exact (hI₁ 0).trans (hI₂ 0).symm
        · exact (Prod.mk.inj hEq).1
        · exact (Prod.mk.inj hEq).2
        · exact (hO₁ 0).trans (hO₂ 0).symm)
      (fun ab _ ↦ ⟨mkC ab.1 ab.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun i ↦ by fin_cases i; rfl, fun j ↦ by fin_cases j; rfl⟩⟩, rfl⟩)
      (fun c hc ↦ by
        obtain ⟨hI, hO⟩ := (Finset.mem_filter.mp hc).2
        have hEq : c = mkC (c w1) (c w2) := by
          funext (w : Fin 4); fin_cases w
          · exact hI 0
          · rfl
          · rfl
          · exact hO 0
        rw [hEq]
        exact Fin.prod_univ_three fun ν : Fin 3 ↦
          (hEulerDiagram col).localAmp ν (mkC (c w1) (c w2)))
  rw [hsum]
  have hp0 : (hEulerDiagram col).adjWires ν0 = {w0, w1} := by
    ext w; rw [mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]; rcases w with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
      simp [hEulerDiagram, ν0, w0, w1, Fin.ext_iff]
  have hp1 : (hEulerDiagram col).adjWires ν1 = {w1, w2} := by
    ext w; rw [mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]; rcases w with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
      simp [hEulerDiagram, ν1, w1, w2, Fin.ext_iff]
  have hp2 : (hEulerDiagram col).adjWires ν2 = {w2, w3} := by
    ext w; rw [mem_adjWires_iff, Finset.mem_insert, Finset.mem_singleton]; rcases w with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
      simp [hEulerDiagram, ν2, w2, w3, Fin.ext_iff]
  have hne01 : w0 ≠ w1 := show (0 : Fin 4) ≠ 1 by decide
  have hne12 : w1 ≠ w2 := show (1 : Fin 4) ≠ 2 by decide
  have hne23 : w2 ≠ w3 := show (2 : Fin 4) ≠ 3 by decide
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : ((1 : ZMod 2) + 1).val = 0 := rfl
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h2Z : ∀ (ν : (hEulerDiagram col).Node) (u v : (hEulerDiagram col).Wire),
      (hEulerDiagram col).nodeType ν = .Z → (hEulerDiagram col).adjWires ν = {u, v} →
      ∀ c, (hEulerDiagram col).localAmp ν c = if c u = c v then Complex.I ^ (c u).val else 0 := by
    intro ν u v ht hp c
    rw [(hEulerDiagram col).localAmp_Z ht, hp]
    have hph : (hEulerDiagram col).phase ν = Real.pi / 2 := rfl
    rw [hph, exp_I_pi_div_two]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    generalize c u = a; generalize c v = b
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp only [hval0, hval1, pow_zero, pow_one, ↓reduceIte,
        (by decide : (0 : ZMod 2) ≠ 1), (by decide : (1 : ZMod 2) ≠ 0)] <;> norm_num
  have h2X : ∀ (ν : (hEulerDiagram col).Node) (u v : (hEulerDiagram col).Wire),
      (hEulerDiagram col).nodeType ν = .X → u ≠ v → (hEulerDiagram col).adjWires ν = {u, v} →
      ∀ c, (hEulerDiagram col).localAmp ν c =
        (2 : ℂ)⁻¹ * (1 + Complex.I * (-1 : ℂ) ^ (c u + c v).val) := by
    intro ν u v ht hne hp c
    rw [(hEulerDiagram col).localAmp_X ht, hp, Finset.card_pair hne, Finset.sum_pair hne]
    have hph : (hEulerDiagram col).phase ν = Real.pi / 2 := rfl
    rw [hph, exp_I_pi_div_two, inv_sqrt_two_sq]
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) * (2 : ℂ)⁻¹ := by
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    field_simp [sqrt_two_ne_zero]; exact hsq.symm
  cases col with
  | Z =>
    have h0 : ∀ a b, (hEulerDiagram .Z).localAmp ν0 (mkC a b) =
        if x 0 = a then Complex.I ^ (x 0).val else 0 :=
      fun a b ↦ h2Z ν0 w0 w1 rfl hp0 (mkC a b)
    have h1 : ∀ a b, (hEulerDiagram .Z).localAmp ν1 (mkC a b) =
        (2 : ℂ)⁻¹ * (1 + Complex.I * (-1 : ℂ) ^ (a + b).val) :=
      fun a b ↦ h2X ν1 w1 w2 rfl hne12 hp1 (mkC a b)
    have h2 : ∀ a b, (hEulerDiagram .Z).localAmp ν2 (mkC a b) =
        if b = y 0 then Complex.I ^ b.val else 0 :=
      fun a b ↦ h2Z ν2 w2 w3 rfl hp2 (mkC a b)
    simp_rw [h0, h1, h2]
    rw [Fintype.sum_eq_single (x 0, y 0)]
    · simp only [↓reduceIte]
      rw [hinv, ← exp_neg_I_pi_div_four_mul]
      set E : ℂ := Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
      generalize x 0 = u; generalize y 0 = v
      rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one v with rfl | rfl
      · simp only [zero_add, zero_mul, hval0, pow_zero, one_mul, mul_one]; ring
      · simp only [zero_add, zero_mul, hval0, hval1, pow_zero, pow_one, one_mul]
        linear_combination -(E * (2 : ℂ)⁻¹) * hI2
      · simp only [add_zero, mul_zero, hval0, hval1, pow_zero, pow_one, mul_one]
        linear_combination -(E * (2 : ℂ)⁻¹) * hI2
      · simp only [mul_one, hval1, h11, pow_zero, pow_one]
        linear_combination (E * (2 : ℂ)⁻¹ * (1 + Complex.I)) * hI2
    · intro ab hab
      by_cases h1' : x 0 = ab.1 <;> by_cases h2' : ab.2 = y 0
      · exact (hab (Prod.ext h1'.symm h2')).elim
      · simp [h2']
      · simp [h1']
      · simp [h1']
  | X =>
    have h0 : ∀ a b, (hEulerDiagram .X).localAmp ν0 (mkC a b) =
        (2 : ℂ)⁻¹ * (1 + Complex.I * (-1 : ℂ) ^ (x 0 + a).val) :=
      fun a b ↦ h2X ν0 w0 w1 rfl hne01 hp0 (mkC a b)
    have h1 : ∀ a b, (hEulerDiagram .X).localAmp ν1 (mkC a b) =
        if a = b then Complex.I ^ a.val else 0 :=
      fun a b ↦ h2Z ν1 w1 w2 rfl hp1 (mkC a b)
    have h2 : ∀ a b, (hEulerDiagram .X).localAmp ν2 (mkC a b) =
        (2 : ℂ)⁻¹ * (1 + Complex.I * (-1 : ℂ) ^ (b + y 0).val) :=
      fun a b ↦ h2X ν2 w2 w3 rfl hne23 hp2 (mkC a b)
    simp_rw [h0, h1, h2]
    rw [Fintype.sum_prod_type]
    have h01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    simp_rw [h01, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [↓reduceIte, (by decide : (0 : ZMod 2) ≠ 1), (by decide : (1 : ZMod 2) ≠ 0),
      mul_zero, zero_mul, add_zero, zero_add]
    rw [hinv, ← exp_neg_I_pi_div_four_mul]
    set E : ℂ := Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
    generalize x 0 = u; generalize y 0 = v
    rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v with rfl | rfl
    · simp only [zero_add, add_zero, zero_mul, hval0, hval1, pow_zero, pow_one]
      linear_combination (E * (4 : ℂ)⁻¹ * (Complex.I - 1)) * hI2
    · simp only [zero_add, zero_mul, hval0, hval1, h11, pow_zero, pow_one]
      linear_combination (E * (4 : ℂ)⁻¹ * (-Complex.I - 1)) * hI2
    · simp only [add_zero, mul_zero, hval0, hval1, h11, pow_zero, pow_one]
      linear_combination (E * (4 : ℂ)⁻¹ * (-Complex.I - 1)) * hI2
    · simp only [mul_one, hval0, hval1, h11, pow_zero, pow_one]
      linear_combination (E * (4 : ℂ)⁻¹ * (3 + Complex.I)) * hI2

/-- LHS of scalar rule `(s2)`: a `1`-legged `col(α)` spider connected to a `1`-legged
`col.flip(0)` spider. -/
@[expose]
def s2Lhs (col : SpiderColor) (α : ℝ) : ZXDiagram.{0} 0 0 where
  Node := Bool
  Wire := Unit
  adj _ _ := True
  nodeType b := Bool.rec col.toNodeType col.flip.toNodeType b
  phase b := Bool.rec α 0 b
  inputs := ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  outputs := ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  scalar := 1
  phase_H b h := by cases b <;> cases col <;> cases h
  card_adj_H b h := by cases b <;> cases col <;> cases h
  wire_endpoints _ := by simp

/-- Exact semantics of scalar rule `(s2)`: `col(α) — col.flip(0)` equals scalar `√2`. -/
theorem eval_s2Lhs (col : SpiderColor) (α : ℝ) :
    (s2Lhs col α).eval = (emptyDiagram (Real.sqrt 2 : ℂ)).eval := by
  ext y x
  rw [eval_emptyDiagram, eval_apply]
  have hsc : (s2Lhs col α).scalar = 1 := rfl
  rw [hsc, one_mul]
  let νF : (s2Lhs col α).Node := false
  let νT : (s2Lhs col α).Node := true
  let w0 : (s2Lhs col α).Wire := ()
  let e : ((s2Lhs col α).Wire → ZMod 2) ≃ ZMod 2 := Equiv.funUnique Unit (ZMod 2)
  rw [Fintype.sum_equiv e _
    (fun a ↦ (s2Lhs col α).localAmp νF (fun _ ↦ a) * (s2Lhs col α).localAmp νT (fun _ ↦ a))
    (fun c ↦ by
      have hIO : (∀ i : Fin 0, c ((s2Lhs col α).inputs i) = x i) ∧
          (∀ j : Fin 0, c ((s2Lhs col α).outputs j) = y j) :=
        ⟨fun i ↦ i.elim0, fun j ↦ j.elim0⟩
      rw [ite_eq_left hIO]
      have hEq : c = fun _ ↦ e c := funext fun () ↦ rfl
      conv_lhs => rw [hEq]
      exact (Fintype.prod_bool fun b : Bool ↦ (s2Lhs col α).localAmp b (fun _ ↦ e c)).trans
        (mul_comm _ _))]
  have hadj : ∀ b : (s2Lhs col α).Node, (s2Lhs col α).adjWires b = {w0} := fun b ↦ by
    ext u; rw [mem_adjWires_iff, Finset.mem_singleton]
    rcases u with ⟨⟩; exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
  have h01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h01, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have h2inv : ((Real.sqrt 2 : ℂ)⁻¹) * 2 = (Real.sqrt 2 : ℂ) := by
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    field_simp [sqrt_two_ne_zero]; exact hsq.symm
  cases col with
  | Z =>
    have hF : ∀ a : ZMod 2, (s2Lhs .Z α).localAmp νF (fun _ ↦ a) =
        if a = 0 then (1 : ℂ) else Complex.exp (Complex.I * (α : ℂ)) := by
      intro a; rw [(s2Lhs .Z α).localAmp_Z (ν := νF) rfl, hadj νF]
      have hph : (s2Lhs .Z α).phase νF = α := rfl; rw [hph]
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp
    have hT : ∀ a : ZMod 2, (s2Lhs .Z α).localAmp νT (fun _ ↦ a) =
        if a = 0 then (Real.sqrt 2 : ℂ) else 0 := by
      intro a; rw [(s2Lhs .Z α).localAmp_X (ν := νT) rfl, hadj νT]
      have hph : (s2Lhs .Z α).phase νT = 0 := rfl; rw [hph]
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · simp only [Finset.card_singleton, pow_one, Finset.sum_singleton, ZMod.val_zero,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, pow_zero, one_mul, ↓reduceIte]
        have h11 : (1 : ℂ) + 1 = 2 := by norm_num
        rw [h11, h2inv]
      · simp only [Finset.card_singleton, pow_one, Finset.sum_singleton, ZMod.val_one,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, pow_one, one_mul,
          (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte]
        norm_num
    simp [hF, hT]
  | X =>
    have hF : ∀ a : ZMod 2, (s2Lhs .X α).localAmp νF (fun _ ↦ a) =
        (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.exp (Complex.I * (α : ℂ)) * (-1 : ℂ) ^ a.val) := by
      intro a; rw [(s2Lhs .X α).localAmp_X (ν := νF) rfl, hadj νF]
      have hph : (s2Lhs .X α).phase νF = α := rfl; rw [hph]; simp
    have hT : ∀ a : ZMod 2, (s2Lhs .X α).localAmp νT (fun _ ↦ a) = 1 := by
      intro a; rw [(s2Lhs .X α).localAmp_Z (ν := νT) rfl, hadj νT]
      have hph : (s2Lhs .X α).phase νT = 0 := rfl; rw [hph]
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp
    simp only [hF, hT, mul_one, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
    calc _ = (Real.sqrt 2 : ℂ)⁻¹ * 2 := by ring
      _ = _ := h2inv

end ZXDiagram

end Papers.arxiv_2603_09580
