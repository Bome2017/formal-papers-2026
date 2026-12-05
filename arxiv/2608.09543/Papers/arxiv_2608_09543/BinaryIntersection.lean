module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Khazaei, "Separating Abelian and
   Homomorphic Entropy Cones", arXiv:2608.09543 (v1), https://arxiv.org/abs/2608.09543v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09543.BinaryReduction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Certified Normal-Subgroup Intersection (`eq:intersection-recipe`)

This module implements the certified normal-subgroup intersection operation `interRep` on
`GCoordBV` / `GCoord` from Appendix A (`eq:intersection-recipe`) of Shahram Khazaei,
*Separating Abelian and Homomorphic Entropy Cones* (`arXiv:2608.09543v1`), and proves its
validity (`interRep_valid`) and exact subgroup correctness (`interRep_toSubgroup`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_09543

open scoped Pointwise commutatorElement

private lemma zmod2_add_self''' (a : ZMod 2) : a + a = 0 :=
  (by decide : ∀ x : ZMod 2, x + x = 0) a

private lemma zmod2_eq_zero_or_one''' (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a

/-- Lift a projection bitvector `rem : BitVec 8` through an echelon lift list `L`. -/
@[expose] def liftFromLifts : List (Fin 8 × GCoordBV) → BitVec 8 → GCoordBV → GCoordBV
  | [], _, acc => acc
  | row :: rest, rem, acc =>
    if rem.getLsbD row.1.val then
      match rem ^^^ row.2.u with
      | ⟨⟨ru, hru⟩⟩ => match mulBV acc row.2 with
        | ⟨⟨⟨au, hau⟩⟩, ⟨⟨ac, hac⟩⟩⟩ =>
          liftFromLifts rest ⟨⟨ru, hru⟩⟩ ⟨⟨⟨au, hau⟩⟩, ⟨⟨ac, hac⟩⟩⟩
    else liftFromLifts rest rem acc

@[simp] theorem liftFromLifts_nil (rem : BitVec 8) (acc : GCoordBV) :
    liftFromLifts [] rem acc = acc := rfl

@[simp] theorem liftFromLifts_cons (row : Fin 8 × GCoordBV) (rest : List (Fin 8 × GCoordBV))
    (rem : BitVec 8) (acc : GCoordBV) :
    liftFromLifts (row :: rest) rem acc =
      if rem.getLsbD row.1.val then liftFromLifts rest (rem ^^^ row.2.u) (mulBV acc row.2)
      else liftFromLifts rest rem acc := by
  dsimp [liftFromLifts]; split_ifs <;> rfl

/-- Central mismatch `(m(u) * n(u)⁻¹).c` in `BitVec 35` for lifts of `u` in `r₁, r₂`. -/
@[expose] def deltaCentral (r₁ r₂ : NormalRep) (u : BitVec 8) : BitVec 35 :=
  (liftFromLifts r₁.lifts u ⟨0#8, 0#35⟩).c ^^^ (liftFromLifts r₂.lifts u ⟨0#8, 0#35⟩).c

/-- Adjust `m(u)` by a central witness from Zassenhaus sum decomposition `E` to obtain an element
of `r₁.toSubgroup ⊓ r₂.toSubgroup` projecting to `u`. -/
@[expose] def liftInterWith (r₁ r₂ : NormalRep)
    (E : List (Fin 35 × BitVec 35 × BitVec 35)) (u : BitVec 8) : GCoordBV :=
  let m := liftFromLifts r₁.lifts u ⟨0#8, 0#35⟩
  let n := liftFromLifts r₂.lifts u ⟨0#8, 0#35⟩
  let res := reducePairBV E (m.c ^^^ n.c, 0#35)
  ⟨u, m.c ^^^ res.2⟩

/-- Lift `u : BitVec 8` to an element of `r₁.toSubgroup ⊓ r₂.toSubgroup` via Zassenhaus
sum decomposition. -/
@[expose] def liftInter (r₁ r₂ : NormalRep) (u : BitVec 8) : GCoordBV :=
  let C₁ := r₁.cBasis.map Prod.snd
  let C₂ := r₂.cBasis.map Prod.snd
  let E := (elimLeftBV ((C₁.map fun a ↦ (a, a)) ++ (C₂.map fun b ↦ (b, 0#35)))).1
  liftInterWith r₁ r₂ E u

/-- Construct a certified `NormalRep` for the subgroup intersection
`r₁.toSubgroup ⊓ r₂.toSubgroup` (`eq:intersection-recipe`). -/
@[expose] def interRep (r₁ r₂ : NormalRep) : NormalRep :=
  let C₁ := r₁.cBasis.map Prod.snd
  let C₂ := r₂.cBasis.map Prod.snd
  let U₁ := r₁.lifts.map fun row ↦ row.2.u
  let U₂ := r₂.lifts.map fun row ↦ row.2.u
  let zC := elimLeftBV ((C₁.map fun a ↦ (a, a)) ++ (C₂.map fun b ↦ (b, 0#35)))
  let Iu := zassenhausInterBV U₁ U₂
  let uBasis := (elimLeftBV
    ((C₁.map fun c ↦ (c, 0#8)) ++ (C₂.map fun c ↦ (c, 0#8)) ++
      (Iu.map fun row ↦ (deltaCentral r₁ r₂ row.2, row.2)))).2
  ⟨uBasis.map fun row ↦ (row.1, liftInterWith r₁ r₂ zC.1 row.2), zC.2⟩

private lemma mulBV_u (x y : GCoordBV) : (mulBV x y).u = x.u ^^^ y.u := rfl

private lemma liftFromLifts_u_aux (L : List (Fin 8 × GCoordBV)) (rem : BitVec 8) (acc : GCoordBV) :
    (liftFromLifts L rem acc).u =
      acc.u ^^^ rem ^^^ reduceBV (L.map fun row ↦ (row.1, row.2.u)) rem := by
  induction L generalizing rem acc with
  | nil => simp [BitVec.xor_assoc, BitVec.xor_self]
  | cons row rest ih =>
    rw [liftFromLifts_cons, List.map_cons, reduceBV_cons]
    by_cases hb : rem.getLsbD row.1.val
    · simp only [hb, ↓reduceIte, ih, mulBV_u]
      have hcancel : ∀ a b c : BitVec 8, a ^^^ b ^^^ (c ^^^ b) = a ^^^ c := fun a b c ↦
        BitVec.eq_of_getLsbD_eq fun j _ ↦ by
          simp only [BitVec.getLsbD_xor]
          cases a.getLsbD j <;> cases b.getLsbD j <;> cases c.getLsbD j <;> rfl
      rw [hcancel]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, ih]

private lemma liftFromLifts_mem (H : Subgroup GCoord) (L : List (Fin 8 × GCoordBV))
    (hL : ∀ row ∈ L, bvToGCoord row.2 ∈ H) (rem : BitVec 8) (acc : GCoordBV)
    (hacc : bvToGCoord acc ∈ H) : bvToGCoord (liftFromLifts L rem acc) ∈ H := by
  induction L generalizing rem acc with
  | nil => exact hacc
  | cons row rest ih =>
    rw [liftFromLifts_cons]
    split_ifs
    · refine ih (fun r hr ↦ hL r (List.mem_cons_of_mem row hr)) _ _ ?_
      rw [bvToGCoord_mulBV]
      exact H.mul_mem hacc (hL row List.mem_cons_self)
    · exact ih (fun r hr ↦ hL r (List.mem_cons_of_mem row hr)) _ _ hacc

/-- Lifting a vector in `piSubgroup r.toSubgroup` via `liftFromLifts` yields an element of
`r.toSubgroup` with the exact target projection. -/
theorem liftFromLifts_spec {r : NormalRep} (hv : r.valid = true) {u : BitVec 8}
    (hu : bvToV8 u ∈ piSubgroup r.toSubgroup) :
    (liftFromLifts r.lifts u ⟨0#8, 0#35⟩).u = u ∧
    bvToGCoord (liftFromLifts r.lifts u ⟨0#8, 0#35⟩) ∈ r.toSubgroup := by
  have hl_ech : isEchelonBV (r.lifts.map fun row ↦ (row.1, row.2.u)) = true :=
    (r.valid_eq_true_iff.mp hv).1
  rw [(normalRep_pi_and_central hv).1] at hu
  have hred : reduceBV (r.lifts.map fun row ↦ (row.1, row.2.u)) u = 0#8 :=
    (reduceBV_eq_zero_iff hl_ech u).mpr hu
  refine ⟨?_, ?_⟩
  · rw [liftFromLifts_u_aux, hred, BitVec.zero_xor, BitVec.xor_zero]
  · refine liftFromLifts_mem r.toSubgroup r.lifts (fun row hrow ↦ ?_) u ⟨0#8, 0#35⟩ ?_
    · rw [NormalRep.toSubgroup_def]
      exact Subgroup.subset_closure (Or.inl ⟨row, hrow, rfl⟩)
    · rw [bvToGCoord_zero]; exact r.toSubgroup.one_mem

private lemma toSubmoduleBV_eq_spanBV_snd {n : ℕ} (B : EchelonBV n) :
    toSubmoduleBV B = spanBV (B.map Prod.snd) := by
  rw [toSubmoduleBV_def, spanBV_def]
  have hs : {v | ∃ r ∈ B, bvToVec r.2 = v} = {v | ∃ x ∈ B.map Prod.snd, bvToVec x = v} := by
    ext v
    exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r.2, List.mem_map_of_mem hr, h⟩,
      fun ⟨x, hx, h⟩ ↦ let ⟨r, hr, hrx⟩ := List.mem_map.mp hx; ⟨r, hr, hrx ▸ h⟩⟩
  rw [hs]

private lemma bvToC35_mem_centralSubmodule_iff {r : NormalRep} (hv : r.valid = true)
    (x : BitVec 35) :
    bvToC35 x ∈ centralSubmodule r.toSubgroup ↔ bvToVec x ∈ spanBV (r.cBasis.map Prod.snd) := by
  rw [(normalRep_pi_and_central hv).2, Submodule.mem_comap, ← toSubmoduleBV_eq_spanBV_snd]
  change c35ToFin35 (bvToC35 x) ∈ toSubmoduleBV r.cBasis ↔ _
  rw [c35ToFin35_bvToC35]

private lemma bvToV8_mem_piSubgroup_iff {r : NormalRep} (hv : r.valid = true) (u : BitVec 8) :
    bvToV8 u ∈ piSubgroup r.toSubgroup ↔
      bvToVec u ∈ spanBV (r.lifts.map fun row ↦ row.2.u) := by
  rw [(normalRep_pi_and_central hv).1, toSubmoduleBV_eq_spanBV_snd, List.map_map]
  rfl

private lemma gCoord_mul_pair_c {m₁ m₂ n₁ n₂ : GCoord} (h1 : m₁.u = n₁.u) (h2 : m₂.u = n₂.u) :
    ((m₁ * m₂) * (n₁ * n₂)⁻¹).c = (m₁ * n₁⁻¹).c + (m₂ * n₂⁻¹).c := by
  have hp1 := gCoord_list_prod_mul_inv [(m₁, n₁)] (fun p hp ↦ by
    rw [List.mem_singleton.mp hp]; exact h1)
  have hp2 := gCoord_list_prod_mul_inv [(m₂, n₂)] (fun p hp ↦ by
    rw [List.mem_singleton.mp hp]; exact h2)
  have hp12 := gCoord_list_prod_mul_inv [(m₁, n₁), (m₂, n₂)] (fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h1
    · rw [List.mem_singleton.mp hp']; exact h2)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero] at hp1 hp2 hp12
  rw [congrArg GCoord.c hp12, congrArg GCoord.c hp1, congrArg GCoord.c hp2]

private lemma prod_liftFromLifts_spec {H : Subgroup GCoord} (L : List (Fin 8 × BitVec 8))
    (f : Fin 8 × BitVec 8 → GCoord) (hf : ∀ row ∈ L, f row ∈ H ∧ (f row).u = bvToVec row.2) :
    (L.map f).prod ∈ H ∧ (L.map f).prod.u = (L.map fun row ↦ bvToVec row.2).sum := by
  induction L with
  | nil => simp [H.one_mem]
  | cons a rest ih =>
    rcases ih (fun r hr ↦ hf r (List.mem_cons_of_mem a hr)) with ⟨ihH, ihu⟩
    rcases hf a List.mem_cons_self with ⟨haH, hau⟩
    exact ⟨H.mul_mem haH ihH, by simp [GCoord.mul_u, hau, ihu]⟩

private lemma pairSpanBV_mem_of_spanBV_left {k n : ℕ} (xs : List (BitVec k))
    (pairs : List (BitVec k × BitVec n)) (hxs : ∀ x ∈ xs, (x, 0#n) ∈ pairs)
    {v : Fin k → ZMod 2} (hv : v ∈ spanBV xs) : (v, (0 : Fin n → ZMod 2)) ∈ pairSpanBV pairs := by
  rw [spanBV_def] at hv
  induction hv using Submodule.span_induction with
  | mem _ hw =>
    rcases hw with ⟨x, hx, rfl⟩
    rw [pairSpanBV_def]
    exact Submodule.subset_span ⟨(x, 0#n), hxs x hx, by simp⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => simpa using Submodule.add_mem _ ha hb
  | smul s _ _ ha =>
    rcases zmod2_eq_zero_or_one''' s with rfl | rfl
    · rw [zero_smul]; exact Submodule.zero_mem _
    · simpa using ha

private lemma inter_uBasis_eq_piSubgroup {r₁ r₂ : NormalRep}
    (hv₁ : r₁.valid = true) (hv₂ : r₂.valid = true) :
    let C₁ := r₁.cBasis.map Prod.snd
    let C₂ := r₂.cBasis.map Prod.snd
    let U₁ := r₁.lifts.map fun row ↦ row.2.u
    let U₂ := r₂.lifts.map fun row ↦ row.2.u
    let Iu := zassenhausInterBV U₁ U₂
    let pairs := (C₁.map fun c ↦ (c, 0#8)) ++ (C₂.map fun c ↦ (c, 0#8)) ++
      (Iu.map fun row ↦ (deltaCentral r₁ r₂ row.2, row.2))
    toSubmoduleBV (elimLeftBV pairs).2 = piSubgroup (r₁.toSubgroup ⊓ r₂.toSubgroup) := by
  dsimp only
  set C₁ := r₁.cBasis.map Prod.snd; set C₂ := r₂.cBasis.map Prod.snd
  set U₁ := r₁.lifts.map fun row ↦ row.2.u; set U₂ := r₂.lifts.map fun row ↦ row.2.u
  set Iu := zassenhausInterBV U₁ U₂
  set pairs := (C₁.map fun c ↦ (c, 0#8)) ++ (C₂.map fun c ↦ (c, 0#8)) ++
    (Iu.map fun row ↦ (deltaCentral r₁ r₂ row.2, row.2))
  have hIu_eq : toSubmoduleBV Iu = piSubgroup r₁.toSubgroup ⊓ piSubgroup r₂.toSubgroup := by
    rw [toSubmoduleBV_zassenhausInterBV U₁ U₂]; ext u; rw [← bvToVec_vecToBV u]
    exact (and_congr (bvToV8_mem_piSubgroup_iff hv₁ _) (bvToV8_mem_piSubgroup_iff hv₂ _)).symm
  ext v; rw [← pairSpanBV_fst_zero_mem_elimLeftBV pairs]; constructor
  · intro hv
    have hP : ∀ z ∈ pairSpanBV pairs, ∃ m ∈ r₁.toSubgroup, ∃ n ∈ r₂.toSubgroup,
        m.u = z.2 ∧ n.u = z.2 ∧
        ((m * n⁻¹).c + fin35ToC35 z.1) ∈
          centralSubmodule r₁.toSubgroup ⊔ centralSubmodule r₂.toSubgroup := by
      intro z hz; rw [pairSpanBV_def] at hz
      induction hz using Submodule.span_induction with
      | mem _ hw =>
        rcases hw with ⟨p, hp, rfl⟩
        rcases List.mem_append.mp hp with hp12 | hp3
        · rcases List.mem_append.mp hp12 with hp1 | hp2
          · rcases List.mem_map.mp hp1 with ⟨c, hc, rfl⟩
            refine ⟨1, r₁.toSubgroup.one_mem, 1, r₂.toSubgroup.one_mem, by simp, by simp, ?_⟩
            have hcm : bvToC35 c ∈ centralSubmodule r₁.toSubgroup := by
              rw [bvToC35_mem_centralSubmodule_iff hv₁, spanBV_def]
              exact Submodule.subset_span ⟨c, hc, rfl⟩
            dsimp only
            rw [inv_one, mul_one, GCoord.one_c, zero_add]
            exact Submodule.mem_sup_left hcm
          · rcases List.mem_map.mp hp2 with ⟨c, hc, rfl⟩
            refine ⟨1, r₁.toSubgroup.one_mem, 1, r₂.toSubgroup.one_mem, by simp, by simp, ?_⟩
            have hcn : bvToC35 c ∈ centralSubmodule r₂.toSubgroup := by
              rw [bvToC35_mem_centralSubmodule_iff hv₂, spanBV_def]
              exact Submodule.subset_span ⟨c, hc, rfl⟩
            dsimp only
            rw [inv_one, mul_one, GCoord.one_c, zero_add]
            exact Submodule.mem_sup_right hcn
        · rcases List.mem_map.mp hp3 with ⟨row, hrow, rfl⟩
          have hrow_in : bvToVec row.2 ∈ toSubmoduleBV Iu := by
            rw [toSubmoduleBV_def]; exact Submodule.subset_span ⟨row, hrow, rfl⟩
          rw [hIu_eq, Submodule.mem_inf] at hrow_in
          rcases liftFromLifts_spec hv₁ hrow_in.1 with ⟨hm_u, hm_in⟩
          rcases liftFromLifts_spec hv₂ hrow_in.2 with ⟨hn_u, hn_in⟩
          set mBV := liftFromLifts r₁.lifts row.2 ⟨0#8, 0#35⟩
          set nBV := liftFromLifts r₂.lifts row.2 ⟨0#8, 0#35⟩
          refine ⟨bvToGCoord mBV, hm_in, bvToGCoord nBV, hn_in,
            by rw [bvToGCoord_u]; exact congrArg bvToV8 hm_u,
            by rw [bvToGCoord_u]; exact congrArg bvToV8 hn_u, ?_⟩
          have hpair := gCoord_list_prod_mul_inv [(bvToGCoord mBV, bvToGCoord nBV)] (fun p hp ↦ by
            rw [List.mem_singleton.mp hp]; simp [hm_u, hn_u])
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            List.sum_cons, List.sum_nil, add_zero] at hpair
          dsimp only
          rw [congrArg GCoord.c hpair, bvToGCoord_c, bvToGCoord_c, ← bvToC35_xor]
          change bvToC35 (deltaCentral r₁ r₂ row.2) + bvToC35 (deltaCentral r₁ r₂ row.2) ∈ _
          rw [← bvToC35_xor, BitVec.xor_self, bvToC35_zero]
          exact Submodule.zero_mem _
      | zero =>
        refine ⟨1, r₁.toSubgroup.one_mem, 1, r₂.toSubgroup.one_mem, rfl, rfl, ?_⟩
        rw [inv_one, mul_one, GCoord.one_c, Prod.fst_zero, fin35ToC35_zero, add_zero]
        exact Submodule.zero_mem _
      | add z₁ z₂ _ _ ha hb =>
        rcases ha with ⟨m₁, hm₁, n₁, hn₁, hm₁u, hn₁u, hc₁⟩
        rcases hb with ⟨m₂, hm₂, n₂, hn₂, hm₂u, hn₂u, hc₂⟩
        refine ⟨m₁ * m₂, r₁.toSubgroup.mul_mem hm₁ hm₂, n₁ * n₂, r₂.toSubgroup.mul_mem hn₁ hn₂,
          by simp [hm₁u, hm₂u], by simp [hn₁u, hn₂u], ?_⟩
        rw [gCoord_mul_pair_c (hm₁u.trans hn₁u.symm) (hm₂u.trans hn₂u.symm), Prod.fst_add,
          fin35ToC35_add]
        rw [show (m₁ * n₁⁻¹).c + (m₂ * n₂⁻¹).c + (fin35ToC35 z₁.1 + fin35ToC35 z₂.1) =
            ((m₁ * n₁⁻¹).c + fin35ToC35 z₁.1) + ((m₂ * n₂⁻¹).c + fin35ToC35 z₂.1) by
          abel]
        exact Submodule.add_mem _ hc₁ hc₂
      | smul s _ _ ha =>
        rcases zmod2_eq_zero_or_one''' s with rfl | rfl
        · refine ⟨1, r₁.toSubgroup.one_mem, 1, r₂.toSubgroup.one_mem, by simp, by simp, ?_⟩
          rw [zero_smul, inv_one, mul_one, GCoord.one_c, Prod.fst_zero, fin35ToC35_zero, add_zero]
          exact Submodule.zero_mem _
        · simpa using ha
    rcases hP (0, v) hv with ⟨m, hm, n, hn, hmv, hnv, hcmn⟩
    dsimp only at hmv hnv
    rw [fin35ToC35_zero, add_zero] at hcmn
    exact hmv ▸ (mem_piSubgroup_inf_iff hm hn (hmv.trans hnv.symm)).mpr hcmn
  · intro hv_pi; rcases (mem_piSubgroup_iff _ _).mp hv_pi with ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    have hxu_iu : x.u ∈ toSubmoduleBV Iu := by
      rw [hIu_eq]
      exact Submodule.mem_inf.mpr
        ⟨(mem_piSubgroup_iff _ _).mpr ⟨x, hx₁, rfl⟩, (mem_piSubgroup_iff _ _).mpr ⟨x, hx₂, rfl⟩⟩
    have hS_aux : ∀ u₀ ∈ toSubmoduleBV Iu, ∃ S : List (Fin 8 × BitVec 8),
        (∀ row ∈ S, row ∈ Iu) ∧ u₀ = (S.map fun row ↦ bvToVec row.2).sum := fun u₀ hu₀ ↦ by
      rw [toSubmoduleBV_def] at hu₀
      induction hu₀ using Submodule.span_induction with
      | mem _ hw =>
        rcases hw with ⟨row, hrow, rfl⟩
        exact ⟨[row], fun r hr ↦ (List.mem_singleton.mp hr) ▸ hrow, by simp⟩
      | zero => exact ⟨[], (fun _ h ↦ nomatch h), rfl⟩
      | add _ _ _ _ ha hb =>
        rcases ha with ⟨S₁, hS₁, hu₁⟩; rcases hb with ⟨S₂, hS₂, hu₂⟩
        exact ⟨S₁ ++ S₂, fun r hr ↦ (List.mem_append.mp hr).elim (hS₁ r) (hS₂ r),
          by simp [hu₁, hu₂]⟩
      | smul s _ _ ha =>
        rcases zmod2_eq_zero_or_one''' s with rfl | rfl
        · exact ⟨[], (fun _ h ↦ nomatch h), by simp⟩
        · simpa using ha
    rcases hS_aux x.u hxu_iu with ⟨S, hSIu, hSsum⟩
    let mOf : Fin 8 × BitVec 8 → GCoord :=
      fun row ↦ bvToGCoord (liftFromLifts r₁.lifts row.2 ⟨0#8, 0#35⟩)
    let nOf : Fin 8 × BitVec 8 → GCoord :=
      fun row ↦ bvToGCoord (liftFromLifts r₂.lifts row.2 ⟨0#8, 0#35⟩)
    have hrow_spec : ∀ row ∈ S,
        (mOf row ∈ r₁.toSubgroup ∧ (mOf row).u = bvToVec row.2) ∧
        (nOf row ∈ r₂.toSubgroup ∧ (nOf row).u = bvToVec row.2) := fun row hrow ↦ by
      have hmem : bvToVec row.2 ∈ toSubmoduleBV Iu := by
        rw [toSubmoduleBV_def]; exact Submodule.subset_span ⟨row, hSIu row hrow, rfl⟩
      rw [hIu_eq, Submodule.mem_inf] at hmem
      rcases liftFromLifts_spec hv₁ hmem.1 with ⟨hm1, hm2⟩
      rcases liftFromLifts_spec hv₂ hmem.2 with ⟨hn1, hn2⟩
      exact ⟨⟨hm2, by simp [mOf, hm1]⟩, ⟨hn2, by simp [nOf, hn1]⟩⟩
    rcases prod_liftFromLifts_spec S mOf (fun row hr ↦ (hrow_spec row hr).1) with ⟨hmS_in, hmS_u⟩
    rcases prod_liftFromLifts_spec S nOf (fun row hr ↦ (hrow_spec row hr).2) with ⟨hnS_in, hnS_u⟩
    let L := S.map fun row ↦ (mOf row, nOf row)
    set mS := (S.map mOf).prod; set nS := (S.map nOf).prod
    have hmSu : mS.u = x.u := hmS_u.trans hSsum.symm
    have hnSu : nS.u = x.u := hnS_u.trans hSsum.symm
    have hxmu : (x * mS⁻¹).u = 0 := by ext i; simp [hmSu, zmod2_add_self''']
    have hxnu : (x * nS⁻¹).u = 0 := by ext i; simp [hnSu, zmod2_add_self''']
    have hc₁_mem : bvToVec (c35ToBV (x * mS⁻¹).c) ∈ spanBV C₁ := by
      rw [← bvToC35_mem_centralSubmodule_iff hv₁, bvToC35_c35ToBV, mem_centralSubmodule_iff,
        ← hxmu]
      exact r₁.toSubgroup.mul_mem hx₁ (r₁.toSubgroup.inv_mem hmS_in)
    have hc₂_mem : bvToVec (c35ToBV (x * nS⁻¹).c) ∈ spanBV C₂ := by
      rw [← bvToC35_mem_centralSubmodule_iff hv₂, bvToC35_c35ToBV, mem_centralSubmodule_iff,
        ← hxnu]
      exact r₂.toSubgroup.mul_mem hx₂ (r₂.toSubgroup.inv_mem hnS_in)
    have hmn_eq : mS * nS⁻¹ = (x * mS⁻¹)⁻¹ * (x * nS⁻¹) := by group
    have hmn_c : (mS * nS⁻¹).c = (x * mS⁻¹).c + (x * nS⁻¹).c := by
      rw [hmn_eq, GCoord.mul_c, GCoord.inv_u, GCoord.inv_c, hxmu, hxnu,
        cocycleF35.map_zero, LinearMap.zero_apply, add_zero, add_zero]
    have hL_prod := gCoord_list_prod_mul_inv L (fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨row, hrow, rfl⟩
      exact (hrow_spec row hrow).1.2.trans (hrow_spec row hrow).2.2.symm)
    have hL_c : (mS * nS⁻¹).c = (S.map fun row ↦ bvToC35 (deltaCentral r₁ r₂ row.2)).sum := by
      have hfst : L.map Prod.fst = S.map mOf := by simp [L]
      have hsnd : L.map Prod.snd = S.map nOf := by simp [L]
      dsimp only [mS, nS]
      rw [← hfst, ← hsnd, congrArg GCoord.c hL_prod, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun row _ ↦ ?_)
      simp [mOf, nOf, deltaCentral]
    have hS_span_aux : ∀ T : List (Fin 8 × BitVec 8), (∀ row ∈ T, row ∈ Iu) →
        (T.map fun row ↦ (bvToVec (deltaCentral r₁ r₂ row.2), bvToVec row.2)).sum ∈
          pairSpanBV pairs := fun T hT ↦ by
      induction T with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.sum_cons]
        refine Submodule.add_mem _ ?_ (ih (fun r hr ↦ hT r (List.mem_cons_of_mem a hr)))
        rw [pairSpanBV_def]
        exact Submodule.subset_span ⟨(deltaCentral r₁ r₂ a.2, a.2),
          List.mem_append_right _ (List.mem_map_of_mem (hT a List.mem_cons_self)), rfl⟩
    have hS_span := hS_span_aux S hSIu
    have hc₁_span : (bvToVec (c35ToBV (x * mS⁻¹).c), (0 : Fin 8 → ZMod 2)) ∈ pairSpanBV pairs :=
      pairSpanBV_mem_of_spanBV_left C₁ pairs
        (fun c hc ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc)))
        hc₁_mem
    have hc₂_span : (bvToVec (c35ToBV (x * nS⁻¹).c), (0 : Fin 8 → ZMod 2)) ∈ pairSpanBV pairs :=
      pairSpanBV_mem_of_spanBV_left C₂ pairs
        (fun c hc ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc)))
        hc₂_mem
    have hsum_all := Submodule.add_mem _ hS_span (Submodule.add_mem _ hc₁_span hc₂_span)
    have hS_pair_fst :
        ((S.map fun row ↦ (bvToVec (deltaCentral r₁ r₂ row.2), bvToVec row.2)).sum).1 =
          c35ToFin35 (mS * nS⁻¹).c := by
      rw [hL_c]
      have hf : ∀ (T : List (Fin 8 × BitVec 8)),
          ((T.map fun row ↦ (bvToVec (deltaCentral r₁ r₂ row.2), bvToVec row.2)).sum).1 =
            c35ToFin35 (T.map fun row ↦ bvToC35 (deltaCentral r₁ r₂ row.2)).sum := fun T ↦ by
        induction T with
        | nil => exact (map_zero c35LinearEquiv).symm
        | cons r ts iht =>
          rw [List.map_cons, List.sum_cons, Prod.fst_add, iht, List.map_cons, List.sum_cons,
            show c35ToFin35 (bvToC35 (deltaCentral r₁ r₂ r.2) + _) =
              c35ToFin35 (bvToC35 (deltaCentral r₁ r₂ r.2)) + c35ToFin35 _ from
                map_add c35LinearEquiv _ _,
            c35ToFin35_bvToC35]
      exact hf S
    have hS_pair_snd :
        ((S.map fun row ↦ (bvToVec (deltaCentral r₁ r₂ row.2), bvToVec row.2)).sum).2 = x.u := by
      rw [hSsum]
      have hs : ∀ (T : List (Fin 8 × BitVec 8)),
          ((T.map fun row ↦ (bvToVec (deltaCentral r₁ r₂ row.2), bvToVec row.2)).sum).2 =
            (T.map fun row ↦ bvToVec row.2).sum := fun T ↦ by
        induction T with
        | nil => rfl
        | cons r ts iht => simp [iht]
      exact hs S
    have htot_eq :
        (S.map fun row ↦ (bvToVec (deltaCentral r₁ r₂ row.2), bvToVec row.2)).sum +
          ((bvToVec (c35ToBV (x * mS⁻¹).c), (0 : Fin 8 → ZMod 2)) +
           (bvToVec (c35ToBV (x * nS⁻¹).c), (0 : Fin 8 → ZMod 2))) = (0, x.u) := by
      apply Prod.ext
      · rw [Prod.fst_add, hS_pair_fst, hmn_c, Prod.fst_add,
          show c35ToFin35 ((x * mS⁻¹).c + (x * nS⁻¹).c) =
            c35ToFin35 (x * mS⁻¹).c + c35ToFin35 (x * nS⁻¹).c from map_add c35LinearEquiv _ _,
          bvToVec_c35ToBV, bvToVec_c35ToBV]
        funext i; simp only [Pi.add_apply]; exact zmod2_add_self''' _
      · simp [hS_pair_snd]
    rwa [htot_eq] at hsum_all

private lemma liftInterWith_mem_and_u {r₁ r₂ : NormalRep} (hv₁ : r₁.valid = true)
    (hv₂ : r₂.valid = true) {u : BitVec 8}
    (hu : bvToV8 u ∈ piSubgroup (r₁.toSubgroup ⊓ r₂.toSubgroup)) :
    let C₁ := r₁.cBasis.map Prod.snd
    let C₂ := r₂.cBasis.map Prod.snd
    let E := (elimLeftBV ((C₁.map fun a ↦ (a, a)) ++ (C₂.map fun b ↦ (b, 0#35)))).1
    (liftInterWith r₁ r₂ E u).u = u ∧
    bvToGCoord (liftInterWith r₁ r₂ E u) ∈ r₁.toSubgroup ⊓ r₂.toSubgroup := by
  dsimp only [liftInterWith]
  refine ⟨rfl, ?_⟩
  have hu₁ : bvToV8 u ∈ piSubgroup r₁.toSubgroup :=
    piSubgroup_mono (inf_le_left : r₁.toSubgroup ⊓ r₂.toSubgroup ≤ r₁.toSubgroup) hu
  have hu₂ : bvToV8 u ∈ piSubgroup r₂.toSubgroup :=
    piSubgroup_mono (inf_le_right : r₁.toSubgroup ⊓ r₂.toSubgroup ≤ r₂.toSubgroup) hu
  rcases liftFromLifts_spec hv₁ hu₁ with ⟨hm_u, hm_in⟩
  rcases liftFromLifts_spec hv₂ hu₂ with ⟨hn_u, hn_in⟩
  set mBV := liftFromLifts r₁.lifts u ⟨0#8, 0#35⟩
  set nBV := liftFromLifts r₂.lifts u ⟨0#8, 0#35⟩
  set d := mBV.c ^^^ nBV.c
  have hm_eq_u : (bvToGCoord mBV).u = bvToV8 u := by rw [bvToGCoord_u, hm_u]
  have hn_eq_u : (bvToGCoord nBV).u = bvToV8 u := by rw [bvToGCoord_u, hn_u]
  have hpair := gCoord_list_prod_mul_inv [(bvToGCoord mBV, bvToGCoord nBV)] (fun p hp ↦ by
    rw [List.mem_singleton.mp hp]; exact hm_eq_u.trans hn_eq_u.symm)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero] at hpair
  have hmc_eq : (bvToGCoord mBV * (bvToGCoord nBV)⁻¹).c = bvToC35 d := by
    rw [congrArg GCoord.c hpair, bvToGCoord_c, bvToGCoord_c, ← bvToC35_xor]
  have hd_cent : bvToC35 d ∈ centralSubmodule r₁.toSubgroup ⊔ centralSubmodule r₂.toSubgroup := by
    rw [← hmc_eq]
    exact (mem_piSubgroup_inf_iff hm_in hn_in (hm_eq_u.trans hn_eq_u.symm)).mp
      (hm_eq_u ▸ hu)
  have hd_span : bvToVec d ∈ spanBV (r₁.cBasis.map Prod.snd) ⊔ spanBV (r₂.cBasis.map Prod.snd) := by
    rcases Submodule.mem_sup.mp hd_cent with ⟨w₁, hw₁, w₂, hw₂, hsum⟩
    have hw1' : bvToVec (c35ToBV w₁) ∈ spanBV (r₁.cBasis.map Prod.snd) := by
      rw [← bvToC35_mem_centralSubmodule_iff hv₁, bvToC35_c35ToBV]; exact hw₁
    have hw2' : bvToVec (c35ToBV w₂) ∈ spanBV (r₂.cBasis.map Prod.snd) := by
      rw [← bvToC35_mem_centralSubmodule_iff hv₂, bvToC35_c35ToBV]; exact hw₂
    have hdeq : bvToVec d = bvToVec (c35ToBV w₁) + bvToVec (c35ToBV w₂) := by
      rw [← c35ToFin35_bvToC35 d, ← hsum,
        show c35ToFin35 (w₁ + w₂) = c35ToFin35 w₁ + c35ToFin35 w₂ from map_add c35LinearEquiv _ _,
        bvToVec_c35ToBV, bvToVec_c35ToBV]
    rw [hdeq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hw1') (Submodule.mem_sup_right hw2')
  have hz := reducePairBV_zassenhaus_sum_spec (r₁.cBasis.map Prod.snd) (r₂.cBasis.map Prod.snd) d
  set E := (elimLeftBV (((r₁.cBasis.map Prod.snd).map fun a ↦ (a, a)) ++
    ((r₂.cBasis.map Prod.snd).map fun b ↦ (b, 0#35)))).1
  set res := reducePairBV E (d, 0#35)
  have hres0 : res.1 = 0#35 := hz.1.mpr hd_span
  rcases hz.2 hres0 with ⟨hres₁, hres₂⟩
  have hres₁_in : (⟨0, bvToC35 res.2⟩ : GCoord) ∈ r₁.toSubgroup := by
    rw [← mem_centralSubmodule_iff]
    exact (bvToC35_mem_centralSubmodule_iff hv₁ res.2).mpr hres₁
  have hres₂_in : (⟨0, bvToC35 (d ^^^ res.2)⟩ : GCoord) ∈ r₂.toSubgroup := by
    rw [← mem_centralSubmodule_iff]
    exact (bvToC35_mem_centralSubmodule_iff hv₂ (d ^^^ res.2)).mpr hres₂
  have hu_eq : bvToGCoord ⟨u, mBV.c ^^^ res.2⟩ = ⟨0, bvToC35 res.2⟩ * bvToGCoord mBV := by
    apply GCoord.ext
    · simp [hm_u]
    · simp [bvToC35_xor, add_comm]
  have hv_eq : bvToGCoord ⟨u, mBV.c ^^^ res.2⟩ =
      ⟨0, bvToC35 (d ^^^ res.2)⟩ * bvToGCoord nBV := by
    apply GCoord.ext
    · simp [hn_u]
    · simp only [bvToGCoord_c, bvToC35_xor, GCoord.mul_c,
        cocycleF35.map_zero, LinearMap.zero_apply, add_zero, d]
      have hadd_cancel : ∀ a b r : ZMod 2, a + r = a + b + r + b := fun a b r ↦ by
        calc a + r = a + r + (b + b) := by rw [zmod2_add_self''', add_zero]
          _ = a + b + r + b := by abel
      apply Prod.ext <;> funext i <;>
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> exact hadd_cancel _ _ _
  exact ⟨hu_eq ▸ r₁.toSubgroup.mul_mem hres₁_in hm_in,
    hv_eq ▸ r₂.toSubgroup.mul_mem hres₂_in hn_in⟩

/-- Lifting `u ∈ piSubgroup (r₁.toSubgroup ⊓ r₂.toSubgroup)` via `liftInter` yields an element
of `r₁.toSubgroup ⊓ r₂.toSubgroup` projecting to `u`. -/
theorem liftInter_spec {r₁ r₂ : NormalRep} (hv₁ : r₁.valid = true) (hv₂ : r₂.valid = true)
    {u : BitVec 8} (hu : bvToV8 u ∈ piSubgroup (r₁.toSubgroup ⊓ r₂.toSubgroup)) :
    (liftInter r₁ r₂ u).u = u ∧ bvToGCoord (liftInter r₁ r₂ u) ∈ r₁.toSubgroup ⊓ r₂.toSubgroup :=
  liftInterWith_mem_and_u hv₁ hv₂ hu

/-- `interRep r₁ r₂` is a valid `NormalRep` whenever `r₁` and `r₂` are valid. -/
theorem interRep_valid {r₁ r₂ : NormalRep} (hv₁ : r₁.valid = true) (hv₂ : r₂.valid = true) :
    (interRep r₁ r₂).valid = true := by
  have : r₁.toSubgroup.Normal := NormalRep.normal_of_valid hv₁
  have : r₂.toSubgroup.Normal := NormalRep.normal_of_valid hv₂
  have hnorm : (r₁.toSubgroup ⊓ r₂.toSubgroup).Normal := Subgroup.normal_inf_normal _ _
  dsimp only [interRep]
  set C₁ := r₁.cBasis.map Prod.snd; set C₂ := r₂.cBasis.map Prod.snd
  set U₁ := r₁.lifts.map fun row ↦ row.2.u; set U₂ := r₂.lifts.map fun row ↦ row.2.u
  set zC := elimLeftBV ((C₁.map fun a ↦ (a, a)) ++ (C₂.map fun b ↦ (b, 0#35)))
  set Iu := zassenhausInterBV U₁ U₂
  set pairs := (C₁.map fun c ↦ (c, 0#8)) ++ (C₂.map fun c ↦ (c, 0#8)) ++
    (Iu.map fun row ↦ (deltaCentral r₁ r₂ row.2, row.2))
  set uBasis := (elimLeftBV pairs).2
  have huBasis_ech : isEchelonBV uBasis = true := (elimLeftBV_spec pairs).2.1
  have hzC_ech : isEchelonBV zC.2 = true := (elimLeftBV_spec _).2.1
  have hu_pi := inter_uBasis_eq_piSubgroup hv₁ hv₂
  change toSubmoduleBV uBasis = piSubgroup (r₁.toSubgroup ⊓ r₂.toSubgroup) at hu_pi
  have hlifts_mem : ∀ row ∈ uBasis.map fun r ↦ (r.1, liftInterWith r₁ r₂ zC.1 r.2),
      bvToGCoord row.2 ∈ r₁.toSubgroup ⊓ r₂.toSubgroup ∧
      (row.1, row.2.u) ∈ uBasis := by
    intro row hrow
    rcases List.mem_map.mp hrow with ⟨row₀, hrow₀, rfl⟩
    have hmem_pi : bvToV8 row₀.2 ∈ piSubgroup (r₁.toSubgroup ⊓ r₂.toSubgroup) := by
      rw [← hu_pi, toSubmoduleBV_def]
      exact Submodule.subset_span ⟨row₀, hrow₀, rfl⟩
    rcases liftInterWith_mem_and_u hv₁ hv₂ hmem_pi with ⟨hu_eq, hmem⟩
    have hrw : (row₀.1, (liftInterWith r₁ r₂ zC.1 row₀.2).u) = row₀ := Prod.ext rfl hu_eq
    exact ⟨hmem, hrw ▸ hrow₀⟩
  have hmap_eq : (uBasis.map fun row ↦ (row.1, liftInterWith r₁ r₂ zC.1 row.2)).map
      (fun row ↦ (row.1, row.2.u)) = uBasis := by
    rw [List.map_map]
    exact (List.map_congr_left fun row₀ _ ↦ Prod.ext rfl rfl).trans (List.map_id uBasis)
  have hcent_eq : ∀ {c : BitVec 35},
      (⟨0, bvToC35 c⟩ : GCoord) ∈ r₁.toSubgroup ⊓ r₂.toSubgroup →
      reduceBV zC.2 c = 0#35 := fun {c} hmem ↦ by
    rw [reduceBV_eq_zero_iff hzC_ech]
    change bvToVec c ∈ toSubmoduleBV (zassenhausInterBV C₁ C₂)
    rw [toSubmoduleBV_zassenhausInterBV C₁ C₂, Submodule.mem_inf]
    exact ⟨(bvToC35_mem_centralSubmodule_iff hv₁ c).mp ((mem_centralSubmodule_iff _ _).mpr hmem.1),
      (bvToC35_mem_centralSubmodule_iff hv₂ c).mp ((mem_centralSubmodule_iff _ _).mpr hmem.2)⟩
  rw [NormalRep.valid_eq_true_iff]
  dsimp only
  refine ⟨by rw [hmap_eq]; exact huBasis_ech, hzC_ech, fun row hrow ↦ ?_, fun row hrow k ↦ ?_⟩
  · have hmem := (hlifts_mem row hrow).1
    have hsq_mem : (⟨0, bvToC35 (sqBV row.2).c⟩ : GCoord) ∈ r₁.toSubgroup ⊓ r₂.toSubgroup := by
      have hyeq : (⟨0, bvToC35 (sqBV row.2).c⟩ : GCoord) = bvToGCoord (sqBV row.2) :=
        GCoord.ext (by simp only [bvToGCoord_u, sqBV_u, bvToVec_zero]) rfl
      rw [hyeq, bvToGCoord_sqBV]
      exact (r₁.toSubgroup ⊓ r₂.toSubgroup).pow_mem hmem 2
    exact hcent_eq hsq_mem
  · have hmem := (hlifts_mem row hrow).1
    have hcm_mem : (⟨0, bvToC35 (commBV row.2 (gCoordBV k)).c⟩ : GCoord) ∈
        r₁.toSubgroup ⊓ r₂.toSubgroup := by
      have hyeq : (⟨0, bvToC35 (commBV row.2 (gCoordBV k)).c⟩ : GCoord) =
          bvToGCoord (commBV row.2 (gCoordBV k)) :=
        GCoord.ext (by simp only [bvToGCoord_u, commBV_u, bvToVec_zero]) rfl
      rw [hyeq, bvToGCoord_commBV, bvToGCoord_gCoordBV, commutatorElement_def, mul_assoc,
        mul_assoc]
      refine (r₁.toSubgroup ⊓ r₂.toSubgroup).mul_mem hmem ?_
      simpa [mul_assoc] using hnorm.conj_mem (bvToGCoord row.2)⁻¹
        ((r₁.toSubgroup ⊓ r₂.toSubgroup).inv_mem hmem) (gCoord k)
    exact hcent_eq hcm_mem

/-- Exact correctness of `interRep`:
`(interRep r₁ r₂).toSubgroup = r₁.toSubgroup ⊓ r₂.toSubgroup`. -/
theorem interRep_toSubgroup {r₁ r₂ : NormalRep} (hv₁ : r₁.valid = true) (hv₂ : r₂.valid = true) :
    (interRep r₁ r₂).toSubgroup = r₁.toSubgroup ⊓ r₂.toSubgroup := by
  have hv_inter := interRep_valid hv₁ hv₂
  rcases normalRep_pi_and_central hv_inter with ⟨hpi_inter, hc_inter⟩
  dsimp only [interRep] at hpi_inter hc_inter ⊢
  set C₁ := r₁.cBasis.map Prod.snd; set C₂ := r₂.cBasis.map Prod.snd
  set U₁ := r₁.lifts.map fun row ↦ row.2.u; set U₂ := r₂.lifts.map fun row ↦ row.2.u
  set zC := elimLeftBV ((C₁.map fun a ↦ (a, a)) ++ (C₂.map fun b ↦ (b, 0#35)))
  set Iu := zassenhausInterBV U₁ U₂
  set pairs := (C₁.map fun c ↦ (c, 0#8)) ++ (C₂.map fun c ↦ (c, 0#8)) ++
    (Iu.map fun row ↦ (deltaCentral r₁ r₂ row.2, row.2))
  set uBasis := (elimLeftBV pairs).2
  have hu_pi := inter_uBasis_eq_piSubgroup hv₁ hv₂
  change toSubmoduleBV uBasis = piSubgroup (r₁.toSubgroup ⊓ r₂.toSubgroup) at hu_pi
  have hmap_eq : (uBasis.map fun row ↦ (row.1, liftInterWith r₁ r₂ zC.1 row.2)).map
      (fun row ↦ (row.1, row.2.u)) = uBasis := by
    rw [List.map_map]
    exact (List.map_congr_left fun row₀ _ ↦ Prod.ext rfl rfl).trans (List.map_id uBasis)
  have hc_sub : toSubmoduleBV zC.2 = spanBV C₁ ⊓ spanBV C₂ :=
    toSubmoduleBV_zassenhausInterBV C₁ C₂
  have hle : (⟨uBasis.map fun row ↦ (row.1, liftInterWith r₁ r₂ zC.1 row.2), zC.2⟩ :
      NormalRep).toSubgroup ≤ r₁.toSubgroup ⊓ r₂.toSubgroup := by
    rw [NormalRep.toSubgroup_def, Subgroup.closure_le]
    rintro g (⟨row, hrow, rfl⟩ | ⟨row, hrow, rfl⟩)
    · rcases List.mem_map.mp hrow with ⟨row₀, hrow₀, rfl⟩
      have hmem_pi : bvToV8 row₀.2 ∈ piSubgroup (r₁.toSubgroup ⊓ r₂.toSubgroup) := by
        rw [← hu_pi, toSubmoduleBV_def]
        exact Submodule.subset_span ⟨row₀, hrow₀, rfl⟩
      exact (liftInterWith_mem_and_u hv₁ hv₂ hmem_pi).2
    · have hmem : bvToVec row.2 ∈ spanBV C₁ ⊓ spanBV C₂ := by
        rw [← hc_sub, toSubmoduleBV_def]; exact Submodule.subset_span ⟨row, hrow, rfl⟩
      exact ⟨(mem_centralSubmodule_iff _ _).mp
          ((bvToC35_mem_centralSubmodule_iff hv₁ row.2).mpr hmem.1),
        (mem_centralSubmodule_iff _ _).mp
          ((bvToC35_mem_centralSubmodule_iff hv₂ row.2).mpr hmem.2)⟩
  refine eq_of_le_of_pi_of_central hle ?_ ?_
  · rw [hpi_inter, hmap_eq, hu_pi]
  · rw [hc_inter, centralSubmodule_inf]
    intro w hw
    rw [Submodule.mem_inf] at hw
    rw [Submodule.mem_comap, hc_sub, Submodule.mem_inf]
    change c35ToFin35 w ∈ spanBV C₁ ∧ c35ToFin35 w ∈ spanBV C₂
    have hw₁ := (bvToC35_mem_centralSubmodule_iff hv₁ (c35ToBV w)).mp
      (by simpa using hw.1)
    have hw₂ := (bvToC35_mem_centralSubmodule_iff hv₂ (c35ToBV w)).mp
      (by simpa using hw.2)
    rw [bvToVec_c35ToBV] at hw₁ hw₂
    exact ⟨hw₁, hw₂⟩

end Papers.arxiv_2608_09543

end
