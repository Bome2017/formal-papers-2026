module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.PlanarMapCertComplete
public import Papers.arxiv_2607_13677.RadialDPCodec
public import Papers.arxiv_2607_13677.RadialMap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parametric 1-Round Local Certification of Treedepth DP on `R(G)`

This module formalizes the generic `O(log n)`-bit 1-round local certification engine on the
augmented radial graph `R(G)` of a combinatorial planar map `M : PlanarMap G`
(`main.tex:1250-1390`), parameterized over a color-subset size `p : ℕ` and an abstract DP protocol
`DPProto p` (instantiated in `RadialDPCertComplete.lean` for both `p = 4` / `FourCycleTable` and
`p = 10` / `FinDPTable`):

1. **Universe-independent planar low-treedepth color bound**:
   `planarColorNum p` and `exists_lowTreedepthColoring_isWagnerPlanar`.
2. **Generic option-stream prefix-merge chain**:
   `OptMergeStep`, `optionPrefixChain_sound`, and `exists_optionPrefixChain`.
3. **Certificate structures, prefix-free codecs, and `O(log B)` bit-length bounds**:
   `DPProto`, `TDLevelData`, `TDNodeRec`, `NodePayload`, `DartSlotAux`, `FaceSlotAux`,
   `DartAuxRec`, `RadialCert`, `radialCertCodec`, and `radialCertCodec_length_le`.
4. **1-round local verifier & soundness (`checkRadialCert`, `radialCert_sound`)**:
   reconstructs `M : PlanarMap G`, a `planarColorNum p`-coloring of `V ⊕ Face M`, a `SpanningTD`
   on every connected component of every `≤ p`-color induced subgraph of `R(G)`, exact `ancInfo`
   equality, `Nodup` child lists, and verified bottom-up DP tables satisfying `proto.checkRoot` at
   every component root.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Universe-Independent Planar Low-Treedepth Color Bound -/

section PlanarColoring

/-- Universal constant treedepth bound for `≤ p`-color induced subgraphs of finite Wagner-planar
graphs (extracted from `admitsLowTreedepthColorings_isWagnerPlanar`). -/
noncomputable def planarTDHeight (p : ℕ) : ℕ :=
  (admitsLowTreedepthColorings_iff.mp admitsLowTreedepthColorings_isWagnerPlanar.{0}).choose p

/-- Universal constant number of colors sufficient for a `p`-low-treedepth coloring of any finite
Wagner-planar graph (`main.tex:809-810`, from `admitsLowTreedepthColorings_isWagnerPlanar`). -/
noncomputable def planarColorNum (p : ℕ) : ℕ :=
  (admitsLowTreedepthColorings_iff.mp
    admitsLowTreedepthColorings_isWagnerPlanar.{0}).choose_spec.choose p

/-- Spanning-tree treedepth height bound `2 ^ planarTDHeight p` for `≤ p`-color components of finite
Wagner-planar graphs. -/
@[expose]
noncomputable def planarTreeHeight (p : ℕ) : ℕ :=
  2 ^ planarTDHeight p

/-- Every finite Wagner-planar graph (in any universe `u`) admits a `planarColorNum p`-coloring
whose `≤ p`-color induced subgraphs have treedepth at most `planarTDHeight p`. -/
theorem exists_lowTreedepthColoring_isWagnerPlanar.{u} {p : ℕ} (hp : 1 ≤ p) {W : Type u} [Finite W]
    {H : SimpleGraph W} (hW : H.IsWagnerPlanar) :
    ∃ φ : W → Fin (planarColorNum p),
      ∀ I : Finset (Fin (planarColorNum p)), I.card ≤ p →
        HasTreedepthLe (H.induce {w : W | φ w ∈ I}) (planarTDHeight p) := by
  classical
  have hspec :=
    (admitsLowTreedepthColorings_iff.mp
      admitsLowTreedepthColorings_isWagnerPlanar.{0}).choose_spec.choose_spec
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let H0 : SimpleGraph (Fin (Nat.card W)) := SimpleGraph.comap e.symm H
  have hiso : H0 ≃g H := { toEquiv := e.symm, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hW0 : H0.IsWagnerPlanar := (SimpleGraph.Iso.isWagnerPlanar_iff hiso).mpr hW
  obtain ⟨φ0, hφ0⟩ := hspec H0 hW0 p hp
  let φ : W → Fin (planarColorNum p) := fun w ↦ φ0 (e w)
  refine ⟨φ, fun I hI ↦ ?_⟩
  have htd0 : HasTreedepthLe (H0.induce {v | φ0 v ∈ I}) (planarTDHeight p) := hφ0 I hI
  exact htd0.of_iso
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        change φ0 (e (e.symm y.1)) ∈ I; rw [e.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {x y} ↦ by
        change H.Adj (e.symm (e x.1)) (e.symm (e y.1)) ↔ H.Adj x.1 y.1; simp }

/-- Maximum value of `f : ℕ → ℕ` over `{0, 1, ..., n}`. -/
def maxUpTo (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((List.range (n + 1)).map f).foldr max 0

/-- Every `k ≤ n` satisfies `f k ≤ maxUpTo f n`. -/
theorem le_maxUpTo (f : ℕ → ℕ) {k n : ℕ} (hk : k ≤ n) : f k ≤ maxUpTo f n := by
  have hmem : f k ∈ (List.range (n + 1)).map f :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
  have haux : ∀ (L : List ℕ) (x : ℕ), x ∈ L → x ≤ L.foldr max 0 := by
    intro L x hx
    induction L with
    | nil => simp at hx
    | cons a tl ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | htl
      · exact le_max_left _ _
      · exact le_trans (ih htl) (le_max_right _ _)
  exact haux _ _ hmem

end PlanarColoring

/-! ### 2. Generic Option-Stream Prefix-Merge Chain -/

section OptionPrefixChain

/-- Single prefix-merge transition incorporating an optional table `item` into an optional
accumulator `acc` to yield `out`, using merge relation `chk`. -/
@[expose]
def OptMergeStep {T : Type*} (chk : T → T → T → Prop) (acc item out : Option T) : Prop :=
  match acc, item with
  | none, none => out = none
  | some a, none => out = some a
  | none, some b => out = some b
  | some a, some b => ∃ c, out = some c ∧ chk a b c

/-- Helper: `(L.take (k + 1)).filterMap id` extends `(L.take k).filterMap id` by `L[k]` when
`L[k] = some x`, or leaves it unchanged when `L[k] = none`. -/
private lemma filterMap_take_succ {T : Type*} (L : List (Option T)) {k : ℕ} (hk : k < L.length) :
    (L.take (k + 1)).filterMap id =
      (L.take k).filterMap id ++ match L[k]'hk with | none => [] | some x => [x] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append]
  cases L[k]'hk <;> simp

/-- Helper predicate encapsulating the prefix-chain invariant for `optionPrefixChain_sound`. -/
private def PrefixChainOK {T : Type*} (chk : T → T → T → Prop) (C : List T) (a : Option T) : Prop :=
  (C = [] → a = none) ∧
  (∀ hC : 0 < C.length,
    ∃ pref : Fin C.length → T,
      pref ⟨0, hC⟩ = C[0]'hC ∧
      (∀ (j : ℕ) (hj : j + 1 < C.length),
        chk (pref ⟨j, by omega⟩) (C[j + 1]'hj) (pref ⟨j + 1, hj⟩)) ∧
      a = some (pref ⟨C.length - 1, Nat.sub_lt hC (by omega)⟩))

/-- **Soundness of an option-stream prefix-merge chain**: any accumulator
`acc : Fin L.length → Option T` satisfying the base and `OptMergeStep` recurrences induces a
verified prefix array on `C := L.filterMap id`, ending at `none` iff `C = []` and
`some (pref last)` otherwise. -/
theorem optionPrefixChain_sound {T : Type*} {chk : T → T → T → Prop} {L : List (Option T)}
    (hpos : 0 < L.length) {acc : Fin L.length → Option T}
    (h0 : acc ⟨0, hpos⟩ = L[0]'hpos)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < L.length),
      OptMergeStep chk (acc ⟨i, by omega⟩) (L[i + 1]'hi) (acc ⟨i + 1, hi⟩)) :
    let C := L.filterMap id
    (C = [] → acc ⟨L.length - 1, Nat.sub_lt hpos (by omega)⟩ = none) ∧
    (∀ hC : 0 < C.length,
      ∃ pref : Fin C.length → T,
        pref ⟨0, hC⟩ = C[0]'hC ∧
        (∀ (j : ℕ) (hj : j + 1 < C.length),
          chk (pref ⟨j, by omega⟩) (C[j + 1]'hj) (pref ⟨j + 1, hj⟩)) ∧
        acc ⟨L.length - 1, Nat.sub_lt hpos (by omega)⟩ =
          some (pref ⟨C.length - 1, Nat.sub_lt hC (by omega)⟩)) := by
  have hind : ∀ (m : ℕ) (hm : m < L.length),
      PrefixChainOK chk ((L.take (m + 1)).filterMap id) (acc ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hfm : (L.take 1).filterMap id = match L[0]'hm with | none => [] | some x => [x] := by
        simpa using filterMap_take_succ L hm
      rw [show (0 : ℕ) + 1 = 1 from rfl, hfm]
      cases hl0 : L[0]'hm with
      | none =>
        exact ⟨fun _ ↦ h0.trans hl0, fun h ↦ by simp at h⟩
      | some x =>
        exact ⟨fun h ↦ by simp at h,
          fun _ ↦ ⟨fun _ ↦ x, rfl, fun _ hj ↦ by simp at hj, h0.trans hl0⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨hprev_nil, hprev_pos⟩ := ih (by omega)
      set Cm := (L.take (m + 1)).filterMap id
      have hfm : (L.take (m + 2)).filterMap id =
          Cm ++ match L[m + 1]'hm with | none => [] | some x => [x] :=
        filterMap_take_succ L hm
      have hst := hstep m hm
      rw [show m + 1 + 1 = m + 2 from rfl, hfm]
      cases hlm : L[m + 1]'hm with
      | none =>
        rw [hlm] at hst
        have hacc_eq : acc ⟨m + 1, hm⟩ = acc ⟨m, by omega⟩ := by
          cases ha : acc ⟨m, by omega⟩ <;> (rw [ha] at hst; exact hst)
        rw [List.append_nil, hacc_eq]
        exact ⟨hprev_nil, hprev_pos⟩
      | some b =>
        dsimp only
        rw [hlm] at hst
        by_cases hCm_nil : Cm = []
        · have ha_none : acc ⟨m, by omega⟩ = none := hprev_nil hCm_nil
          rw [ha_none] at hst; dsimp only [OptMergeStep] at hst
          rw [hCm_nil, List.nil_append]
          exact ⟨fun h ↦ by simp at h,
            fun _ ↦ ⟨fun _ ↦ b, rfl, fun _ hj ↦ by simp at hj, hst⟩⟩
        · have hCm_pos : 0 < Cm.length := List.length_pos_iff.mpr hCm_nil
          obtain ⟨pref0, hp0, hps, ha_some⟩ := hprev_pos hCm_pos
          rw [ha_some] at hst; dsimp only [OptMergeStep] at hst
          obtain ⟨c, hacc_c, hchk_c⟩ := hst
          refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
          let pref1 : Fin (Cm ++ [b]).length → T := fun r ↦
            if hr : r.1 < Cm.length then pref0 ⟨r.1, hr⟩ else c
          have hlen1 : (Cm ++ [b]).length = Cm.length + 1 := by simp
          refine ⟨pref1, ?_, fun j hj ↦ ?_, ?_⟩
          · dsimp only [pref1]
            rw [dite_eq_left hCm_pos, hp0, List.getElem_append_left hCm_pos]
          · by_cases hjm : j + 1 < Cm.length
            · dsimp only [pref1]
              rw [dite_eq_left (by omega : j < Cm.length), dite_eq_left hjm,
                List.getElem_append_left hjm]
              exact hps j hjm
            · have hjeq : j = Cm.length - 1 := by omega
              have hjp1 : j + 1 = Cm.length := by omega
              dsimp only [pref1]
              rw [dite_eq_left (by omega : j < Cm.length),
                dite_eq_right (by omega : ¬ j + 1 < Cm.length)]
              have hC_j1 : (Cm ++ [b])[j + 1]'hj = b := by
                rw [List.getElem_append_right (by omega)]
                simp [hjp1]
              rw [hC_j1]
              have hfin : (⟨j, by omega⟩ : Fin Cm.length) =
                  ⟨Cm.length - 1, Nat.sub_lt hCm_pos (by omega)⟩ := Fin.ext hjeq
              rw [hfin]; exact hchk_c
          · dsimp only [pref1]
            rw [dite_eq_right (by omega : ¬ (Cm ++ [b]).length - 1 < Cm.length)]
            exact hacc_c
  have htake : L.take ((L.length - 1) + 1) = L := by
    rw [show L.length - 1 + 1 = L.length by omega, List.take_length]
  have hres := hind (L.length - 1) (Nat.sub_lt hpos (by omega))
  rw [htake] at hres
  exact hres

/-- **Completeness of an option-stream prefix-merge chain**: given a verified prefix array
`pref : Fin (L.filterMap id).length → T`, constructs `acc : Fin L.length → Option T` satisfying
the base/step recurrences, landing at `none` / `some (pref last)`, with every `some x` taken from
`Set.range pref`. -/
theorem exists_optionPrefixChain {T : Type*} {chk : T → T → T → Prop} {L : List (Option T)}
    (hpos : 0 < L.length) (pref : Fin (L.filterMap id).length → T)
    (h0 : ∀ hC : 0 < (L.filterMap id).length, pref ⟨0, hC⟩ = (L.filterMap id)[0]'hC)
    (hs : ∀ (j : ℕ) (hj : j + 1 < (L.filterMap id).length),
      chk (pref ⟨j, by omega⟩) ((L.filterMap id)[j + 1]'hj) (pref ⟨j + 1, hj⟩)) :
    ∃ acc : Fin L.length → Option T,
      acc ⟨0, hpos⟩ = L[0]'hpos ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length),
        OptMergeStep chk (acc ⟨i, by omega⟩) (L[i + 1]'hi) (acc ⟨i + 1, hi⟩)) ∧
      ((L.filterMap id = [] → acc ⟨L.length - 1, Nat.sub_lt hpos (by omega)⟩ = none) ∧
       (∀ hC : 0 < (L.filterMap id).length,
         acc ⟨L.length - 1, Nat.sub_lt hpos (by omega)⟩ =
           some (pref ⟨(L.filterMap id).length - 1, Nat.sub_lt hC (by omega)⟩))) ∧
      (∀ (i : Fin L.length) (x : T), acc i = some x → ∃ j, x = pref j) := by
  have htake_pref : ∀ (m : ℕ), ((L.take m).filterMap id) <+: L.filterMap id := fun m ↦ by
    have hsplit : L = L.take m ++ L.drop m := (List.take_append_drop m L).symm
    conv_rhs => rw [hsplit]
    rw [List.filterMap_append]
    exact List.prefix_append _ _
  have hlen_le : ∀ m : ℕ, ((L.take m).filterMap id).length ≤ (L.filterMap id).length :=
    fun m ↦ (htake_pref m).length_le
  have hget_pref : ∀ (m j : ℕ) (hj : j < ((L.take m).filterMap id).length),
      ((L.take m).filterMap id)[j]'hj = (L.filterMap id)[j]'(lt_of_lt_of_le hj (hlen_le m)) :=
    fun m j hj ↦ (htake_pref m).getElem hj
  let acc : Fin L.length → Option T := fun i ↦
    let len := ((L.take (i.1 + 1)).filterMap id).length
    if hlen : 0 < len then
      some (pref ⟨len - 1, lt_of_lt_of_le (Nat.sub_lt hlen (by omega)) (hlen_le (i.1 + 1))⟩)
    else none
  refine ⟨acc, ?_, fun i hi ↦ ?_, ⟨fun hnil ↦ ?_, fun hC ↦ ?_⟩, fun i x hx ↦ ?_⟩
  · dsimp only [acc]
    have hfm : (L.take 1).filterMap id = match L[0]'hpos with | none => [] | some x => [x] := by
      simpa using filterMap_take_succ L hpos
    cases hl0 : L[0]'hpos with
    | none =>
      have hnil1 : (L.take 1).filterMap id = [] := by rw [hfm, hl0]
      exact dite_eq_right (by rw [show (0 : ℕ) + 1 = 1 from rfl, hnil1]; simp)
    | some b =>
      have hsing : (L.take 1).filterMap id = [b] := by rw [hfm, hl0]
      have hlen1 : ((L.take 1).filterMap id).length = 1 := by rw [hsing]; rfl
      have hC_pos : 0 < (L.filterMap id).length := lt_of_lt_of_le (by omega) (hlen_le 1)
      have h0b : (L.filterMap id)[0]'hC_pos = b := by
        have h1 := hget_pref 1 0 (by omega)
        have h2 : ((L.take 1).filterMap id)[0]'(by omega) = b := by
          simp only [hsing, List.getElem_cons_zero]
        exact h1.symm.trans h2
      rw [dite_eq_left (by omega : 0 < ((L.take 1).filterMap id).length)]
      congr 1
      have hfin : (⟨((L.take 1).filterMap id).length - 1,
          lt_of_lt_of_le (Nat.sub_lt (by omega) (by omega)) (hlen_le 1)⟩ :
          Fin (L.filterMap id).length) = ⟨0, hC_pos⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin, h0 hC_pos, h0b]
  · set len := ((L.take (i + 1)).filterMap id).length
    set len1 := ((L.take (i + 2)).filterMap id).length
    have hfm : (L.take (i + 2)).filterMap id =
        (L.take (i + 1)).filterMap id ++ match L[i + 1]'hi with | none => [] | some x => [x] :=
      filterMap_take_succ L hi
    cases hli : L[i + 1]'hi with
    | none =>
      have hlen_eq : len1 = len := by dsimp only [len1, len]; rw [hfm, hli, List.append_nil]
      dsimp only [OptMergeStep, acc]
      by_cases hpos0 : 0 < len
      · have hpos1 : 0 < len1 := by omega
        rw [dite_eq_left hpos0, dite_eq_left hpos1]
        dsimp only
        congr 1
        exact congrArg pref (Fin.ext (by
          change len1 - 1 = len - 1; omega))
      · have hpos1 : ¬ 0 < len1 := by omega
        rw [dite_eq_right hpos0, dite_eq_right hpos1]
    | some b =>
      have hcat : (L.take (i + 2)).filterMap id = (L.take (i + 1)).filterMap id ++ [b] := by
        rw [hfm, hli]
      have hlen_eq : len1 = len + 1 := by dsimp only [len1, len]; rw [hcat, List.length_append]; rfl
      have hb_eq :
          (L.filterMap id)[len]'(lt_of_lt_of_le (by omega : len < len1) (hlen_le (i + 2))) = b := by
        have h1 := hget_pref (i + 2) len (by omega)
        have h2 : ((L.take (i + 2)).filterMap id)[len]'(by omega) = b := by
          simp only [hcat]
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
        exact h1.symm.trans h2
      dsimp only [OptMergeStep, acc]
      by_cases hpos0 : 0 < len
      · have hpos1 : 0 < len1 := by omega
        rw [dite_eq_left hpos0, dite_eq_left hpos1]
        refine ⟨pref ⟨len1 - 1, _⟩, rfl, ?_⟩
        have hidx1 : (len - 1) + 1 = len := by omega
        have hidx2 : len1 - 1 = (len - 1) + 1 := by omega
        have hchk := hs (len - 1) (lt_of_lt_of_le (by omega) (hlen_le (i + 2)))
        have hC_eq : (L.filterMap id)[(len - 1) + 1]'(lt_of_lt_of_le (by omega) (hlen_le (i + 2))) =
            b := by
          simpa [hidx1] using hb_eq
        rw [hC_eq] at hchk
        have hfin : (⟨len1 - 1, lt_of_lt_of_le (Nat.sub_lt hpos1 (by omega)) (hlen_le (i + 2))⟩ :
            Fin (L.filterMap id).length) =
            ⟨(len - 1) + 1, lt_of_lt_of_le (by omega) (hlen_le (i + 2))⟩ :=
          Fin.ext (by dsimp only; exact hidx2)
        rw [hfin]; exact hchk
      · have hlen0 : len = 0 := by omega
        have hpos1 : 0 < len1 := by omega
        have hC_pos : 0 < (L.filterMap id).length := lt_of_lt_of_le hpos1 (hlen_le (i + 2))
        rw [dite_eq_right hpos0, dite_eq_left hpos1]
        dsimp only
        congr 1
        have hfin : (⟨len1 - 1, lt_of_lt_of_le (Nat.sub_lt hpos1 (by omega)) (hlen_le (i + 2))⟩ :
            Fin (L.filterMap id).length) = ⟨0, hC_pos⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin, h0 hC_pos]
        simpa [hlen0] using hb_eq
  · dsimp only [acc]
    have htake : L.take ((L.length - 1) + 1) = L := by
      rw [show L.length - 1 + 1 = L.length by omega, List.take_length]
    exact dite_eq_right (by rw [htake, hnil]; simp)
  · dsimp only [acc]
    have htake : L.take ((L.length - 1) + 1) = L := by
      rw [show L.length - 1 + 1 = L.length by omega, List.take_length]
    have hpos_last : 0 < ((L.take ((L.length - 1) + 1)).filterMap id).length := by rwa [htake]
    rw [dite_eq_left hpos_last]
    congr 1; exact congrArg pref (Fin.ext (by dsimp only; rw [htake]))
  · dsimp only [acc] at hx
    split_ifs at hx with hlen
    exact ⟨_, (Option.some.inj hx).symm⟩

end OptionPrefixChain

/-! ### 3. Parametric DP Protocol, Certificate Structures, and `O(log B)` Codecs -/

section ProtoAndCodecs

/-- Abstract treedepth-DP protocol at color-subset parameter `p : ℕ` (spanning-tree height
`planarTreeHeight p`). -/
structure DPProto (p : ℕ) where
  /-- Table type at boundary size `t : ℕ`. -/
  Tab : ℕ → Type
  /-- Prefix-free bitstring codec for `Tab t`. -/
  tabCodec : ∀ t : ℕ, Codec (Tab t)
  /-- Transport of `Tab` along a boundary-size equality. -/
  tabCast : ∀ {t₁ t₂ : ℕ}, t₁ = t₂ → Tab t₁ → Tab t₂
  /-- `tabCast rfl` is the identity. -/
  tabCast_rfl : ∀ {t : ℕ} (T : Tab t), tabCast rfl T = T
  /-- Boolean local leaf check at boundary size `t`. -/
  checkLeafB : ∀ t : ℕ, FinAncInfo (t + 1) → ℕ → Tab t → Bool
  /-- Boolean local child-merge check at boundary size `t`. -/
  checkMergeB : ∀ t : ℕ, FinAncInfo t → Tab t → Tab t → Tab t → Bool
  /-- Boolean local parent-promotion check at boundary size `t`. -/
  checkParentB : ∀ t : ℕ, FinAncInfo (t + 1) → Tab (t + 1) → Tab t → Bool
  /-- Boolean root acceptance check at boundary size `0`. -/
  checkRootB : Tab 0 → Bool

/-- Local leaf check proposition for `proto` at boundary size `t`. -/
@[expose]
def DPProto.checkLeaf {p : ℕ} (proto : DPProto p) (t : ℕ)
    (A : FinAncInfo (t + 1)) (vId : ℕ) (T : proto.Tab t) : Prop :=
  proto.checkLeafB t A vId T = true

/-- Local child-merge check proposition for `proto` at boundary size `t`. -/
@[expose]
def DPProto.checkMerge {p : ℕ} (proto : DPProto p) (t : ℕ)
    (A : FinAncInfo t) (T₁ T₂ Tout : proto.Tab t) : Prop :=
  proto.checkMergeB t A T₁ T₂ Tout = true

/-- Local parent-promotion check proposition for `proto` at boundary size `t`. -/
@[expose]
def DPProto.checkParent {p : ℕ} (proto : DPProto p) (t : ℕ)
    (A : FinAncInfo (t + 1)) (Tch : proto.Tab (t + 1)) (T : proto.Tab t) : Prop :=
  proto.checkParentB t A Tch T = true

/-- Root acceptance check proposition for `proto` at boundary size `0`. -/
@[expose]
def DPProto.checkRoot {p : ℕ} (proto : DPProto p) (T : proto.Tab 0) : Prop :=
  proto.checkRootB T = true

/-- Per-node spanning-TD + DP data at tree level `t : ℕ`. -/
structure TDLevelData {p : ℕ} (proto : DPProto p) (t : ℕ) where
  /-- Canonical node ID of the spanning-TD root of this component. -/
  rootId : ℕ
  /-- Canonical node ID of the spanning-TD parent (or self at level `0`). -/
  parentId : ℕ
  /-- Canonical dart attachment tag `((p1, p2), isVertVert)`:
  `true` for a `G`-edge `(w → v)` from parent `w` to child `v`;
  `false` for a vertex-face edge along dart `(v → w)` incident to face `f`. -/
  parentDart : (ℕ × ℕ) × Bool
  /-- Local ancestor graph knowledge for `A(x) ∪ {x}` (size `t + 1`). -/
  ancInfo : FinAncInfo (t + 1)
  /-- DP table for subtree `D(x)` with boundary `A(x)` (size `t`). -/
  tab : proto.Tab t

/-- Dependent level-tagged spanning-TD record for a node in a color subset
(`lvl < planarTreeHeight p`). -/
abbrev TDNodeRec {p : ℕ} (proto : DPProto p) :=
  Σ lvl : Fin (planarTreeHeight p), TDLevelData proto lvl.1

/-- Per-node payload carried by every vertex `v` (directly) and every face `f` (replicated in
`PlanarMapCert.faceData`): a low-treedepth color and one optional `TDNodeRec` per `≤ p`-color
subset. -/
structure NodePayload {p : ℕ} (proto : DPProto p) where
  /-- Low-treedepth color of this node in `R(G)`. -/
  color : Fin (planarColorNum p)
  /-- Spanning-TD + DP entry for each `≤ p`-color subset containing `color`. -/
  entries : Fin (colorSubsets (planarColorNum p) p).length → Option (TDNodeRec proto)

/-- Per-dart auxiliary tables for the vertex cyclic prefix-merge chain around `d.fst` at level `t`.
-/
structure DartSlotAux {p : ℕ} (proto : DPProto p) (t : ℕ) where
  /-- Cumulative table after checking Slot 1 (neighbor vertex `d.snd`). -/
  pref1 : Option (proto.Tab (t + 1))
  /-- Cumulative table after checking Slot 2 (incident face `faceOf M d`). -/
  pref2 : Option (proto.Tab (t + 1))

/-- Per-dart auxiliary state for the face cyclic prefix-merge chain around `faceOf M d` at level
`t`. -/
structure FaceSlotAux {p : ℕ} (proto : DPProto p) (t : ℕ) where
  /-- Prefix OR tracking whether `parentDart` of `f` has been seen along `∂f`. -/
  seenParent : Bool
  /-- Prefix OR tracking for each strict ancestor `i : Fin t` whether it lies on `∂f`. -/
  seenAnc : Fin t → Bool
  /-- Cumulative child-merge DP table along `∂f`. -/
  pref : Option (proto.Tab (t + 1))

/-- Full per-dart auxiliary record carried in `PlanarMapCert.aux` for every dart `d : G.Dart`. -/
structure DartAuxRec {p : ℕ} (proto : DPProto p) where
  /-- Vertex prefix-merge state at `d.fst` for each `≤ p`-color subset. -/
  vertSlot : Fin (colorSubsets (planarColorNum p) p).length →
    Option (Σ lvl : Fin (planarTreeHeight p), DartSlotAux proto lvl.1)
  /-- Face prefix-merge state at `faceOf M d` for each `≤ p`-color subset. -/
  faceSlot : Fin (colorSubsets (planarColorNum p) p).length →
    Option (Σ lvl : Fin (planarTreeHeight p), FaceSlotAux proto lvl.1)

/-- Full 1-round certificate stored at each vertex `v : V` for `RadialDPCert`. -/
structure RadialCert {p : ℕ} (proto : DPProto p) where
  /-- Vertex `v`'s own `NodePayload`. -/
  node : NodePayload proto
  /-- Certified planar map storing face `NodePayload`s and per-dart `DartAuxRec`s. -/
  pmap : PlanarMapCert (NodePayload proto) (DartAuxRec proto)

/-- Codec for `TDLevelData proto t`. -/
def tdLevelDataCodec {p : ℕ} (proto : DPProto p) (t : ℕ) : Codec (TDLevelData proto t) :=
  (pairCodec natCodec
    (pairCodec natCodec
      (pairCodec (pairCodec (pairCodec natCodec natCodec) boolCodec)
        (pairCodec (finAncInfoCodec (t + 1)) (proto.tabCodec t))))).mapEquiv
    { toFun := fun q ↦ ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩
      invFun := fun d ↦ (d.rootId, (d.parentId, (d.parentDart, (d.ancInfo, d.tab))))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Codec for `NodePayload proto`. -/
noncomputable def nodePayloadCodec {p : ℕ} (proto : DPProto p) : Codec (NodePayload proto) :=
  (pairCodec (finCodec (planarColorNum p))
    (finFunCodec (colorSubsets (planarColorNum p) p).length
      (optionCodec
        (sigmaFinCodec (planarTreeHeight p) fun lvl ↦ tdLevelDataCodec proto lvl.1)))).mapEquiv
    { toFun := fun q ↦ ⟨q.1, q.2⟩
      invFun := fun x ↦ (x.color, x.entries)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Codec for `DartSlotAux proto t`. -/
def dartSlotAuxCodec {p : ℕ} (proto : DPProto p) (t : ℕ) : Codec (DartSlotAux proto t) :=
  (pairCodec (optionCodec (proto.tabCodec (t + 1)))
    (optionCodec (proto.tabCodec (t + 1)))).mapEquiv
    { toFun := fun q ↦ ⟨q.1, q.2⟩
      invFun := fun x ↦ (x.pref1, x.pref2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Codec for `FaceSlotAux proto t`. -/
def faceSlotAuxCodec {p : ℕ} (proto : DPProto p) (t : ℕ) : Codec (FaceSlotAux proto t) :=
  (pairCodec boolCodec
    (pairCodec (finFunCodec t boolCodec)
      (optionCodec (proto.tabCodec (t + 1))))).mapEquiv
    { toFun := fun q ↦ ⟨q.1, q.2.1, q.2.2⟩
      invFun := fun x ↦ (x.seenParent, (x.seenAnc, x.pref))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Codec for `DartAuxRec proto`. -/
noncomputable def dartAuxRecCodec {p : ℕ} (proto : DPProto p) : Codec (DartAuxRec proto) :=
  (pairCodec
    (finFunCodec (colorSubsets (planarColorNum p) p).length
      (optionCodec
        (sigmaFinCodec (planarTreeHeight p) fun lvl ↦ dartSlotAuxCodec proto lvl.1)))
    (finFunCodec (colorSubsets (planarColorNum p) p).length
      (optionCodec
        (sigmaFinCodec (planarTreeHeight p) fun lvl ↦ faceSlotAuxCodec proto lvl.1)))).mapEquiv
    { toFun := fun q ↦ ⟨q.1, q.2⟩
      invFun := fun x ↦ (x.vertSlot, x.faceSlot)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Prefix-free bitstring codec for `RadialCert proto`. -/
noncomputable def radialCertCodec {p : ℕ} (proto : DPProto p) : Codec (RadialCert proto) :=
  (pairCodec (nodePayloadCodec proto)
    (planarMapCertCodec (nodePayloadCodec proto) (dartAuxRecCodec proto))).mapEquiv
    { toFun := fun q ↦ ⟨q.1, q.2⟩
      invFun := fun c ↦ (c.node, c.pmap)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Exact bit length of `radialCertCodec`. -/
theorem radialCertCodec_length {p : ℕ} (proto : DPProto p) (c : RadialCert proto) :
    ((radialCertCodec proto).enc c).length =
      ((nodePayloadCodec proto).enc c.node).length +
      ((planarMapCertCodec (nodePayloadCodec proto) (dartAuxRecCodec proto)).enc c.pmap).length :=
  by simp [radialCertCodec]

/-- Uniform `O(log B)` bit-length bound for `nodePayloadCodec`: if every `ℕ` field inside `x` is
`≤ B`, every `edgeFaces` list has length `≤ 2`, and every stored `tab` encodes in `≤ M_tab` bits,
then `x` encodes in `≤ C_np * Nat.log 2 B + D_np + S_num * M_tab` bits. -/
theorem nodePayloadCodec_length_le {p : ℕ} (proto : DPProto p) {B M_tab : ℕ}
    {x : NodePayload proto}
    (hbd : ∀ s, match x.entries s with
      | none => True
      | some ⟨lvl, d⟩ =>
        d.rootId ≤ B ∧ d.parentId ≤ B ∧ d.parentDart.1.1 ≤ B ∧ d.parentDart.1.2 ≤ B ∧
        (∀ i, d.ancInfo.anc i ≤ B) ∧
        (∀ i j, (d.ancInfo.edgeFaces i j).length ≤ 2) ∧
        (∀ i j, ∀ y ∈ d.ancInfo.edgeFaces i j, y ≤ B) ∧
        ((proto.tabCodec lvl.1).enc d.tab).length ≤ M_tab) :
    ((nodePayloadCodec proto).enc x).length ≤
      (2 * Nat.log 2 (planarColorNum p) + 3) +
      (colorSubsets (planarColorNum p) p).length *
        (1 + (2 * Nat.log 2 (planarTreeHeight p) + 3) + (8 * Nat.log 2 B + 13) +
          ((2 * planarTreeHeight p + 4 * planarTreeHeight p * planarTreeHeight p) * Nat.log 2 B +
            (3 * planarTreeHeight p + 15 * planarTreeHeight p * planarTreeHeight p)) + M_tab) := by
  have hcol := finCodec_length_le x.color
  have hent : ((finFunCodec (colorSubsets (planarColorNum p) p).length
      (optionCodec
        (sigmaFinCodec (planarTreeHeight p) fun lvl ↦ tdLevelDataCodec proto lvl.1))).enc
      x.entries).length ≤
      (colorSubsets (planarColorNum p) p).length *
        (1 + (2 * Nat.log 2 (planarTreeHeight p) + 3) + (8 * Nat.log 2 B + 13) +
          ((2 * planarTreeHeight p + 4 * planarTreeHeight p * planarTreeHeight p) * Nat.log 2 B +
            (3 * planarTreeHeight p + 15 * planarTreeHeight p * planarTreeHeight p)) + M_tab) := by
    refine finFunCodec_length_le (colorSubsets (planarColorNum p) p).length _ fun s ↦ ?_
    have hs := hbd s
    rw [optionCodec_length]
    cases he : x.entries s with
    | none => dsimp only; omega
    | some rec =>
      rw [he] at hs
      rcases rec with ⟨lvl, d⟩
      dsimp only at hs ⊢
      obtain ⟨h1, h2, h3, h4, hanc, hefL, hefB, htab⟩ := hs
      have hlvl := finCodec_length_le lvl
      have hl1 := natCodec_length_le_of_le h1
      have hl2 := natCodec_length_le_of_le h2
      have hl3 := natCodec_length_le_of_le h3
      have hl4 := natCodec_length_le_of_le h4
      have hancL := finAncInfoCodec_length_le hanc hefL hefB
      have hle_h : lvl.1 + 1 ≤ planarTreeHeight p := lvl.2
      have hsq_le : (lvl.1 + 1) * (lvl.1 + 1) ≤ planarTreeHeight p * planarTreeHeight p :=
        Nat.mul_le_mul hle_h hle_h
      have hmul_log : (2 * (lvl.1 + 1) + 4 * (lvl.1 + 1) * (lvl.1 + 1)) * Nat.log 2 B ≤
          (2 * planarTreeHeight p + 4 * planarTreeHeight p * planarTreeHeight p) * Nat.log 2 B :=
        Nat.mul_le_mul_right _ (by nlinarith)
      have hconst_le : 3 * (lvl.1 + 1) + 15 * (lvl.1 + 1) * (lvl.1 + 1) ≤
          3 * planarTreeHeight p + 15 * planarTreeHeight p * planarTreeHeight p := by nlinarith
      simp only [sigmaFinCodec_length, tdLevelDataCodec, Codec.mapEquiv_length, pairCodec_length,
        boolCodec_length, Equiv.coe_fn_symm_mk]
      omega
  simp only [nodePayloadCodec, Codec.mapEquiv_length, pairCodec_length, Equiv.coe_fn_symm_mk]
  omega

/-- Uniform bit-length bound for `dartAuxRecCodec`: if every stored `Option (Tab (lvl + 1))`
encodes in `≤ M_tab` bits, then `a : DartAuxRec proto` encodes in `O(1) + 3 * S * M_tab` bits. -/
theorem dartAuxRecCodec_length_le {p : ℕ} (proto : DPProto p) {M_tab : ℕ} {a : DartAuxRec proto}
    (hv : ∀ s, match a.vertSlot s with
      | none => True
      | some ⟨lvl, d⟩ =>
        (∀ T, d.pref1 = some T → ((proto.tabCodec (lvl.1 + 1)).enc T).length ≤ M_tab) ∧
        (∀ T, d.pref2 = some T → ((proto.tabCodec (lvl.1 + 1)).enc T).length ≤ M_tab))
    (hf : ∀ s, match a.faceSlot s with
      | none => True
      | some ⟨lvl, d⟩ =>
        ∀ T, d.pref = some T → ((proto.tabCodec (lvl.1 + 1)).enc T).length ≤ M_tab) :
    ((dartAuxRecCodec proto).enc a).length ≤
      (colorSubsets (planarColorNum p) p).length *
        (1 + (2 * Nat.log 2 (planarTreeHeight p) + 3) + (2 + 2 * M_tab)) +
      (colorSubsets (planarColorNum p) p).length *
        (1 + (2 * Nat.log 2 (planarTreeHeight p) + 3) + (1 + planarTreeHeight p + 1 + M_tab)) := by
  have h1 : ((finFunCodec (colorSubsets (planarColorNum p) p).length
      (optionCodec
        (sigmaFinCodec (planarTreeHeight p) fun lvl ↦ dartSlotAuxCodec proto lvl.1))).enc
      a.vertSlot).length ≤
      (colorSubsets (planarColorNum p) p).length *
        (1 + (2 * Nat.log 2 (planarTreeHeight p) + 3) + (2 + 2 * M_tab)) := by
    refine finFunCodec_length_le (colorSubsets (planarColorNum p) p).length _ fun s ↦ ?_
    have hs := hv s
    rw [optionCodec_length]
    cases he : a.vertSlot s with
    | none => dsimp only; omega
    | some rec =>
      rw [he] at hs
      rcases rec with ⟨lvl, d⟩
      dsimp only at hs ⊢
      have hlvl := finCodec_length_le lvl
      have hp1 : ((optionCodec (proto.tabCodec (lvl.1 + 1))).enc d.pref1).length ≤ 1 + M_tab := by
        rw [optionCodec_length]
        cases hp : d.pref1 with
        | none => dsimp only; omega
        | some T => dsimp only; have := hs.1 T hp; omega
      have hp2 : ((optionCodec (proto.tabCodec (lvl.1 + 1))).enc d.pref2).length ≤ 1 + M_tab := by
        rw [optionCodec_length]
        cases hp : d.pref2 with
        | none => dsimp only; omega
        | some T => dsimp only; have := hs.2 T hp; omega
      simp only [sigmaFinCodec_length, dartSlotAuxCodec, Codec.mapEquiv_length, pairCodec_length,
        Equiv.coe_fn_symm_mk]
      omega
  have h2 : ((finFunCodec (colorSubsets (planarColorNum p) p).length
      (optionCodec
        (sigmaFinCodec (planarTreeHeight p) fun lvl ↦ faceSlotAuxCodec proto lvl.1))).enc
      a.faceSlot).length ≤
      (colorSubsets (planarColorNum p) p).length *
        (1 + (2 * Nat.log 2 (planarTreeHeight p) + 3) + (1 + planarTreeHeight p + 1 + M_tab)) := by
    refine finFunCodec_length_le (colorSubsets (planarColorNum p) p).length _ fun s ↦ ?_
    have hs := hf s
    rw [optionCodec_length]
    cases he : a.faceSlot s with
    | none => dsimp only; omega
    | some rec =>
      rw [he] at hs
      rcases rec with ⟨lvl, d⟩
      dsimp only at hs ⊢
      have hlvl := finCodec_length_le lvl
      have hseen : ((finFunCodec lvl.1 boolCodec).enc d.seenAnc).length ≤ planarTreeHeight p := by
        have := finFunCodec_length_le lvl.1 boolCodec (f := d.seenAnc) (M := 1) (fun _ ↦ by simp)
        have hlt := lvl.2; omega
      have hpr : ((optionCodec (proto.tabCodec (lvl.1 + 1))).enc d.pref).length ≤ 1 + M_tab := by
        rw [optionCodec_length]
        cases hp : d.pref with
        | none => dsimp only; omega
        | some T => dsimp only; have := hs T hp; omega
      simp only [sigmaFinCodec_length, faceSlotAuxCodec, Codec.mapEquiv_length, pairCodec_length,
        boolCodec_length, Equiv.coe_fn_symm_mk]
      omega
  simp only [dartAuxRecCodec, Codec.mapEquiv_length, pairCodec_length, Equiv.coe_fn_symm_mk]
  omega

end ProtoAndCodecs

/-! ### 4. 1-Round Local Verification Predicate and Soundness -/

section LocalCheckAndSoundness

/-- Exact prefix copy of `ancInfo` from a parent at level `t₁` to a child at level `t₂ = t₁ + 1`. -/
@[expose]
def AncCopyFromParent {t₁ t₂ : ℕ} (h : t₁ + 1 = t₂)
    (parA : FinAncInfo (t₁ + 1)) (chA : FinAncInfo (t₂ + 1)) : Prop :=
  (∀ i : Fin (t₁ + 1), chA.anc (Fin.cast h i).castSucc = parA.anc i) ∧
  (∀ i j : Fin (t₁ + 1),
    chA.adjRad (Fin.cast h i).castSucc (Fin.cast h j).castSucc = parA.adjRad i j) ∧
  (∀ i j : Fin (t₁ + 1),
    chA.adjG (Fin.cast h i).castSucc (Fin.cast h j).castSucc = parA.adjG i j) ∧
  (∀ i j : Fin (t₁ + 1),
    chA.edgeFaces (Fin.cast h i).castSucc (Fin.cast h j).castSucc = parA.edgeFaces i j)

/-- Parent-child consistency relation between a parent `TDNodeRec` (`parId`) and child `TDNodeRec`
(`chId`). -/
@[expose]
def ParentChildMatch {p : ℕ} {proto : DPProto p} (parId : ℕ)
    (parR chR : TDNodeRec proto) : Prop :=
  chR.2.rootId = parR.2.rootId ∧
  chR.2.parentId = parId ∧
  ∃ h : parR.1.1 + 1 = chR.1.1, AncCopyFromParent h parR.2.ancInfo chR.2.ancInfo

/-- Extract the optional child DP table (cast to `t + 1`) when `chOpt = some chR` attaches to
parent `parId` with expected `parentDart = tag` and level `t + 1`. -/
@[expose]
def childSlotTab {p : ℕ} (proto : DPProto p) (t : ℕ) (parId : ℕ) (tag : (ℕ × ℕ) × Bool)
    (chOpt : Option (TDNodeRec proto)) : Option (proto.Tab (t + 1)) :=
  match chOpt with
  | none => none
  | some chR =>
    if h : chR.1.1 = t + 1 ∧ chR.2.parentId = parId ∧ chR.2.parentDart = tag then
      some (proto.tabCast h.1 chR.2.tab)
    else none

/-- Evaluation of `childSlotTab` on `none`. -/
@[simp]
theorem childSlotTab_none {p : ℕ} (proto : DPProto p) (t : ℕ) (parId : ℕ) (tag : (ℕ × ℕ) × Bool) :
    childSlotTab proto t parId tag none = none :=
  rfl

/-- Evaluation of `childSlotTab` on `some chR`. -/
theorem childSlotTab_some {p : ℕ} (proto : DPProto p) (t : ℕ) (parId : ℕ) (tag : (ℕ × ℕ) × Bool)
    (chR : TDNodeRec proto) :
    childSlotTab proto t parId tag (some chR) =
      if h : chR.1.1 = t + 1 ∧ chR.2.parentId = parId ∧ chR.2.parentDart = tag then
        some (proto.tabCast h.1 chR.2.tab)
      else none :=
  rfl

/-- Full 1-round local verification proposition `RadialLocalOK proto myId c nbrs` at a vertex
with raw identifier `myId`, own certificate `c : RadialCert proto`, and neighbor `(id, cert)`
finset `nbrs`. -/
@[expose]
def RadialLocalOK {p : ℕ} (proto : DPProto p) (myId : ℕ) (c : RadialCert proto)
    (nbrs : Finset (ℕ × RadialCert proto)) : Prop :=
  -- (0) Certified combinatorial planar map on `G`.
  (let _ : DecidableEq (NodePayload proto) := Classical.decEq _
   let _ : DecidableEq (DartAuxRec proto) := Classical.decEq _
   checkPlanarMapCert myId c.pmap (nbrs.image fun q ↦ (q.1, q.2.pmap)) = true) ∧
  -- (1) For every `≤ p`-color subset `s`, verify all node, edge, and cyclic prefix-merge rules.
  ∀ s : Fin (colorSubsets (planarColorNum p) p).length,
    let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
    -- (1a) Vertex `myId` has an entry iff its color is in `I`.
    ((c.node.entries s).isSome ↔ c.node.color ∈ I) ∧
    -- (1b) Vertex-level checks whenever `c.node.entries s = some recV`.
    (∀ recV : TDNodeRec proto, c.node.entries s = some recV →
      let t := recV.1.1
      let A := recV.2.ancInfo
      -- Ancestor self-entry, diagonal, and vertex-row adjacency / `edgeFaces` exactness.
      A.anc (Fin.last t) = vertNodeId myId ∧
      A.adjRad (Fin.last t) (Fin.last t) = false ∧
      A.adjG (Fin.last t) (Fin.last t) = false ∧
      A.edgeFaces (Fin.last t) (Fin.last t) = [] ∧
      (∀ i : Fin t,
        (A.adjRad i.castSucc (Fin.last t) = true ↔
          ∃ q ∈ nbrs, ∃ r, edgeOutDart myId q.1 c.pmap q.2.pmap = some r ∧
            A.anc i.castSucc = faceNodeId r.faceId) ∧
        A.adjRad (Fin.last t) i.castSucc = A.adjRad i.castSucc (Fin.last t) ∧
        (A.adjG i.castSucc (Fin.last t) = true ↔
          ∃ q ∈ nbrs, A.anc i.castSucc = vertNodeId q.1) ∧
        A.adjG (Fin.last t) i.castSucc = A.adjG i.castSucc (Fin.last t) ∧
        (∀ q ∈ nbrs, A.anc i.castSucc = vertNodeId q.1 →
          ∀ rOut rIn, edgeOutDart myId q.1 c.pmap q.2.pmap = some rOut →
            edgeInDart myId q.1 c.pmap q.2.pmap = some rIn →
            A.edgeFaces i.castSucc (Fin.last t) =
              (if faceNodeId rIn.faceId = faceNodeId rOut.faceId then [faceNodeId rIn.faceId]
               else [faceNodeId rIn.faceId, faceNodeId rOut.faceId]) ∧
            A.edgeFaces (Fin.last t) i.castSucc =
              (if faceNodeId rOut.faceId = faceNodeId rIn.faceId then [faceNodeId rOut.faceId]
               else [faceNodeId rOut.faceId, faceNodeId rIn.faceId])) ∧
        ((¬ ∃ q ∈ nbrs, A.anc i.castSucc = vertNodeId q.1) →
          A.edgeFaces i.castSucc (Fin.last t) = [] ∧
          A.edgeFaces (Fin.last t) i.castSucc = [])) ∧
      -- Root vs non-root parent link for vertex `myId`.
      (if h0 : t = 0 then
        recV.2.rootId = vertNodeId myId ∧ recV.2.parentId = vertNodeId myId ∧
        proto.checkRoot (proto.tabCast h0 recV.2.tab)
       else
        recV.2.rootId ≠ vertNodeId myId ∧
        if recV.2.parentDart.2 then
          ∃ q ∈ nbrs, recV.2.parentDart = ((q.1, myId), true) ∧
            ∃ recW, q.2.node.entries s = some recW ∧
              ParentChildMatch (vertNodeId q.1) recW recV
        else
          ∃ q ∈ nbrs, recV.2.parentDart = ((myId, q.1), false) ∧
            ∃ r, edgeOutDart myId q.1 c.pmap q.2.pmap = some r ∧
              ∃ recF, r.faceData.entries s = some recF ∧
                ParentChildMatch (faceNodeId r.faceId) recF recV) ∧
      -- Edge comparability & root agreement with all `G`-neighbors and incident faces in `I`.
      (∀ q ∈ nbrs, ∀ recW, q.2.node.entries s = some recW →
        recV.2.rootId = recW.2.rootId ∧
        ((∃ i, recW.2.ancInfo.anc i = vertNodeId myId) ∨
         (∃ i, A.anc i = vertNodeId q.1))) ∧
      (∀ q ∈ nbrs, ∀ r, edgeOutDart myId q.1 c.pmap q.2.pmap = some r →
        ∀ recF, r.faceData.entries s = some recF →
          recV.2.rootId = recF.2.rootId ∧
          ((∃ i, recF.2.ancInfo.anc i = vertNodeId myId) ∨
           (∃ i, A.anc i = faceNodeId r.faceId))) ∧
      -- Vertex cyclic prefix-merge chain along outgoing darts (`M.rot`).
      (∀ q ∈ nbrs, ∀ r, edgeOutDart myId q.1 c.pmap q.2.pmap = some r →
        ∃ dAux : DartSlotAux proto t, r.aux.vertSlot s = some ⟨recV.1, dAux⟩ ∧
          let slot1 :=
            childSlotTab proto t (vertNodeId myId) ((myId, q.1), true) (q.2.node.entries s)
          let slot2 :=
            childSlotTab proto t (vertNodeId myId) ((myId, q.1), false) (r.faceData.entries s)
          OptMergeStep (proto.checkMerge (t + 1) A) dAux.pref1 slot2 dAux.pref2 ∧
          (r.rotIdx = 0 → dAux.pref1 = slot1) ∧
          (r.rotIdx + 1 < nbrs.card →
            ∃ q' ∈ nbrs, q'.1 = r.rotNextId ∧
              ∃ r', edgeOutDart myId q'.1 c.pmap q'.2.pmap = some r' ∧
                ∃ dAux' : DartSlotAux proto t, r'.aux.vertSlot s = some ⟨recV.1, dAux'⟩ ∧
                  OptMergeStep (proto.checkMerge (t + 1) A) dAux.pref2
                    (childSlotTab proto t (vertNodeId myId) ((myId, q'.1), true)
                      (q'.2.node.entries s))
                    dAux'.pref1) ∧
          (r.rotIdx + 1 = nbrs.card →
            match dAux.pref2 with
            | none => proto.checkLeaf t A (vertNodeId myId) recV.2.tab
            | some Tlast => proto.checkParent t A Tlast recV.2.tab))) ∧
    -- (1c) Outgoing-dart face checks (face parent-link check + face `faceIdx = 0` base case).
    (∀ q ∈ nbrs, ∀ r, edgeOutDart myId q.1 c.pmap q.2.pmap = some r →
      ((r.faceData.entries s).isSome ↔ r.faceData.color ∈ I) ∧
      ∀ recF : TDNodeRec proto, r.faceData.entries s = some recF →
        let tf := recF.1.1
        (0 < tf → recF.2.parentDart = ((myId, q.1), false) →
          ∃ recV, c.node.entries s = some recV ∧
            ParentChildMatch (vertNodeId myId) recV recF) ∧
        ∃ fAux : FaceSlotAux proto tf, r.aux.faceSlot s = some ⟨recF.1, fAux⟩ ∧
          (r.faceIdx = 0 →
            fAux.seenParent = decide (recF.2.parentDart = ((myId, q.1), false)) ∧
            (∀ i : Fin tf,
              fAux.seenAnc i = decide (vertNodeId myId = recF.2.ancInfo.anc i.castSucc)) ∧
            fAux.pref =
              childSlotTab proto tf (faceNodeId r.faceId) ((myId, q.1), false)
                (c.node.entries s))) ∧
    -- (1d) Incoming-dart face checks (step `d → M.facePerm d` & final `faceIdx + 1 = faceLen`).
    (∀ q ∈ nbrs, ∀ rIn rSym,
      edgeInDart myId q.1 c.pmap q.2.pmap = some rIn →
      edgeOutDart myId q.1 c.pmap q.2.pmap = some rSym →
      ∀ recF : TDNodeRec proto, rIn.faceData.entries s = some recF →
        let tf := recF.1.1
        let AF := recF.2.ancInfo
        ∃ fAux : FaceSlotAux proto tf, rIn.aux.faceSlot s = some ⟨recF.1, fAux⟩ ∧
          (rIn.faceIdx + 1 < rIn.faceLen →
            ∃ q' ∈ nbrs, q'.1 = rSym.rotNextId ∧
              ∃ rNext, edgeOutDart myId q'.1 c.pmap q'.2.pmap = some rNext ∧
                ∃ fAux' : FaceSlotAux proto tf, rNext.aux.faceSlot s = some ⟨recF.1, fAux'⟩ ∧
                  fAux'.seenParent =
                    (fAux.seenParent || decide (recF.2.parentDart = ((myId, q'.1), false))) ∧
                  (∀ i : Fin tf, fAux'.seenAnc i =
                    (fAux.seenAnc i || decide (vertNodeId myId = AF.anc i.castSucc))) ∧
                  OptMergeStep (proto.checkMerge (tf + 1) AF) fAux.pref
                    (childSlotTab proto tf (faceNodeId rIn.faceId) ((myId, q'.1), false)
                      (c.node.entries s))
                    fAux'.pref) ∧
          (rIn.faceIdx + 1 = rIn.faceLen →
            AF.anc (Fin.last tf) = faceNodeId rIn.faceId ∧
            AF.adjRad (Fin.last tf) (Fin.last tf) = false ∧
            AF.adjG (Fin.last tf) (Fin.last tf) = false ∧
            AF.edgeFaces (Fin.last tf) (Fin.last tf) = [] ∧
            (∀ i : Fin tf,
              AF.adjRad i.castSucc (Fin.last tf) = fAux.seenAnc i ∧
              AF.adjRad (Fin.last tf) i.castSucc = fAux.seenAnc i ∧
              AF.adjG i.castSucc (Fin.last tf) = false ∧
              AF.adjG (Fin.last tf) i.castSucc = false ∧
              AF.edgeFaces i.castSucc (Fin.last tf) = [] ∧
              AF.edgeFaces (Fin.last tf) i.castSucc = []) ∧
            (if h0 : tf = 0 then
              recF.2.rootId = faceNodeId rIn.faceId ∧ recF.2.parentId = faceNodeId rIn.faceId ∧
              proto.checkRoot (proto.tabCast h0 recF.2.tab)
             else
              recF.2.rootId ≠ faceNodeId rIn.faceId ∧ fAux.seenParent = true) ∧
            match fAux.pref with
            | none => proto.checkLeaf tf AF (faceNodeId rIn.faceId) recF.2.tab
            | some Tlast => proto.checkParent tf AF Tlast recF.2.tab))

/-- Decidable `Bool` wrapper for `RadialLocalOK` (for use in `LocalVerifier`). -/
noncomputable def checkRadialCert {p : ℕ} (proto : DPProto p) (myId : ℕ) (c : RadialCert proto)
    (nbrs : Finset (ℕ × RadialCert proto)) : Bool :=
  @decide (RadialLocalOK proto myId c nbrs) (Classical.propDecidable _)

/-- Characterization of `checkRadialCert = true`. -/
theorem checkRadialCert_eq_true {p : ℕ} (proto : DPProto p) (myId : ℕ) (c : RadialCert proto)
    (nbrs : Finset (ℕ × RadialCert proto)) :
    checkRadialCert proto myId c nbrs = true ↔ RadialLocalOK proto myId c nbrs := by
  classical
  simp [checkRadialCert]

end LocalCheckAndSoundness

end Papers.arxiv_2607_13677
