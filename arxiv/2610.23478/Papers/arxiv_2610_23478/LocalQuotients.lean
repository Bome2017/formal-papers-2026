module

public import Papers.arxiv_2610_23478.PowerQuotient

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Separating Identities and Absorption Analysis (`§3.2`)

Formalizes Section 3.2 of `arXiv:2610.23478`: `ZVar m` (`Z_m`), `qTerm m` (`Q_m`),
`kTerm m` (`K_m`), `rTerm m` (`R_m`), `sWord m` (`s_m`), `tWord m` (`t_m`), `sSet m` (`S_m`),
central square rigidity (`ind:lem:center`), global validity (`ind:lem:global`), deletion
assignments (`ind:lem:deletion`), exchange (`ind:lem:exchange`), and short/long absorption
(`ind:lem:short`, `ind:lem:long`).
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Separating Identities, Central Rigidity, and Absorption (`§3.2`) -/

section SeparatingIdentities

/-- Separating variable alphabet `Z_m = {a, b_0, ..., b_m, c_0, ..., c_{m-1}}` of size `2m + 2`. -/
inductive ZVar (m : ℕ) : Type
  | a : ZVar m | b (i : Fin (m + 1)) : ZVar m | c (i : Fin m) : ZVar m
  deriving DecidableEq

namespace ZVar

/-- Equivalence `ZVar m ≃ Fin (2 * m + 2)`. -/
def equivFin (m : ℕ) : ZVar m ≃ Fin (2 * m + 2) where
  toFun | .a => ⟨0, by omega⟩ | .b i => ⟨i.1 + 1, by omega⟩ | .c i => ⟨m + 2 + i.1, by omega⟩
  invFun k := if h0 : k.1 = 0 then .a else if hb : k.1 ≤ m + 1 then .b ⟨k.1 - 1, by omega⟩
    else .c ⟨k.1 - (m + 2), by omega⟩
  left_inv z := by
    cases z with
    | a => simp
    | b i => simp [Nat.add_eq_zero_iff, show i.1 + 1 ≤ m + 1 by omega]
    | c i =>
      simp only [show m + 2 + i.1 ≠ 0 by omega, ↓reduceDIte, show ¬ m + 2 + i.1 ≤ m + 1 by omega]
      exact congrArg c (Fin.ext (by dsimp; omega))
  right_inv k := by
    dsimp only; by_cases h0 : k.1 = 0
    · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
    · by_cases hb : k.1 ≤ m + 1 <;> simp only [h0, ↓reduceDIte, hb] <;>
        exact Fin.ext (by dsimp; omega)

instance instFintype (m : ℕ) : Fintype (ZVar m) :=
  Fintype.ofEquiv (Fin (2 * m + 2)) (equivFin m).symm
@[simp] theorem card_zVar (m : ℕ) : Fintype.card (ZVar m) = 2 * m + 2 := by
  rw [Fintype.card_congr (equivFin m), Fintype.card_fin]

/-- Path position along `P_m : b_0, c_0, b_1, c_1, ..., c_{m-1}, b_m`. -/
def pathPos {m : ℕ} : ZVar m → ℕ | .a => 0 | .b i => 2 * i.1 | .c i => 2 * i.1 + 1

theorem exists_zVar_between {m : ℕ} {i : Fin (m + 1)} {j : Fin m}
    (hne0 : i.1 ≠ j.1) (hne1 : i.1 ≠ j.1 + 1) :
    ∃ x : ZVar m, x ≠ .a ∧ x ≠ .b i ∧ x ≠ .c j ∧
      ((pathPos (.b i) < x.pathPos ∧ x.pathPos < pathPos (.c j)) ∨
        (pathPos (.c j) < x.pathPos ∧ x.pathPos < pathPos (.b i))) := by
  rcases Nat.lt_or_gt_of_ne hne0 with hij | hij
  · refine ⟨.c ⟨i.1, by omega⟩, by simp, by simp, fun h ↦ ?_, Or.inl ⟨?_, ?_⟩⟩
    · injection h with h'; have := congrArg Fin.val h'; simp at this; omega
    · simp [pathPos]
    · simp [pathPos]; omega
  · refine ⟨.b ⟨j.1 + 1, by omega⟩, by simp, fun h ↦ ?_, by simp, Or.inr ⟨?_, ?_⟩⟩
    · injection h with h'; have := congrArg Fin.val h'; simp at this; omega
    · simp [pathPos]; omega
    · simp [pathPos]; omega

end ZVar

/-- Left anchor word `a b_0^2 a`. -/
def wLeftAnchor (m : ℕ) : FreeSemigroup (ZVar m) :=
  FreeSemigroup.ofList [.a, .b 0, .b 0, .a] (by simp)
/-- Right anchor word `a b_m a`. -/
def wRightAnchor (m : ℕ) : FreeSemigroup (ZVar m) :=
  FreeSemigroup.ofList [.a, .b (Fin.last m), .a] (by simp)
/-- First edge word `a b_i c_i` (`i < m`). -/
def wEdge1 (m : ℕ) (i : Fin m) : FreeSemigroup (ZVar m) :=
  FreeSemigroup.ofList [.a, .b i.castSucc, .c i] (by simp)
/-- Second edge word `a b_{i+1} c_i` (`i < m`). -/
def wEdge2 (m : ℕ) (i : Fin m) : FreeSemigroup (ZVar m) :=
  FreeSemigroup.ofList [.a, .b i.succ, .c i] (by simp)

@[simp] theorem lift_wLeftAnchor {S : Type*} [Semigroup S] (m : ℕ) (v : ZVar m → S) :
    FreeSemigroup.lift v (wLeftAnchor m) = v .a * v (.b 0) * v (.b 0) * v .a := by
  rw [wLeftAnchor, FreeSemigroup.ofList_def]; simp [FreeSemigroup.lift_mk_eq_foldl, mul_assoc]
@[simp] theorem lift_wRightAnchor {S : Type*} [Semigroup S] (m : ℕ) (v : ZVar m → S) :
    FreeSemigroup.lift v (wRightAnchor m) = v .a * v (.b (Fin.last m)) * v .a := by
  rw [wRightAnchor, FreeSemigroup.ofList_def]; simp [FreeSemigroup.lift_mk_eq_foldl, mul_assoc]
@[simp] theorem lift_wEdge1 {S : Type*} [Semigroup S] (m : ℕ) (i : Fin m) (v : ZVar m → S) :
    FreeSemigroup.lift v (wEdge1 m i) = v .a * v (.b i.castSucc) * v (.c i) := by
  rw [wEdge1, FreeSemigroup.ofList_def]; simp [FreeSemigroup.lift_mk_eq_foldl, mul_assoc]
@[simp] theorem lift_wEdge2 {S : Type*} [Semigroup S] (m : ℕ) (i : Fin m) (v : ZVar m → S) :
    FreeSemigroup.lift v (wEdge2 m i) = v .a * v (.b i.succ) * v (.c i) := by
  rw [wEdge2, FreeSemigroup.ofList_def]; simp [FreeSemigroup.lift_mk_eq_foldl, mul_assoc]

/-- Monomial set of `Q_m`. -/
def qSet (m : ℕ) : Finset (FreeSemigroup (ZVar m)) :=
  {wLeftAnchor m, wRightAnchor m} ∪ Finset.univ.image (wEdge1 m) ∪ Finset.univ.image (wEdge2 m)

@[simp] theorem mem_qSet_iff {m : ℕ} {w : FreeSemigroup (ZVar m)} :
    w ∈ qSet m ↔ w = wLeftAnchor m ∨ w = wRightAnchor m ∨
      (∃ i : Fin m, w = wEdge1 m i) ∨ (∃ i : Fin m, w = wEdge2 m i) := by
  simp only [qSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, eq_comm]; tauto
theorem qSet_nonempty (m : ℕ) : (qSet m).Nonempty := ⟨wLeftAnchor m, by simp [qSet]⟩

/-- Separating sum term `Q_m`. -/
noncomputable def qTerm (m : ℕ) : addIdempSemiring.Term (ZVar m) :=
  finsetToTerm (qSet m) (qSet_nonempty m)
@[simp] theorem wordSupport_qTerm (m : ℕ) : (qTerm m).wordSupport = qSet m :=
  wordSupport_finsetToTerm (qSet m) (qSet_nonempty m)
@[simp] theorem realize_qTerm {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] (m : ℕ) (v : ZVar m → S) :
    (qTerm m).realize v = finsetSum (qSet m) (qSet_nonempty m) (FreeSemigroup.lift v) :=
  realize_finsetToTerm (qSet m) (qSet_nonempty m) v

/-- List enumerating `ZVar m` and quintuple word `K_m = (\prod_{z ∈ Z_m} z)^5`. -/
def zVarList (m : ℕ) : List (ZVar m) :=
  .a :: (List.finRange (m + 1)).map .b ++ (List.finRange m).map .c
@[simp] theorem mem_zVarList (m : ℕ) (z : ZVar m) : z ∈ zVarList m := by
  cases z <;> simp [zVarList, List.mem_finRange]

/-- Quintuple full-support word `K_m = (\prod_{z ∈ Z_m} z)^5`. -/
def kWord (m : ℕ) : FreeSemigroup (ZVar m) :=
  let u := FreeSemigroup.ofList (zVarList m) (by simp [zVarList]); u * u * u * u * u
@[simp] theorem vars_kWord (m : ℕ) : (kWord m).vars = Finset.univ := by
  ext z; simp [kWord, FreeSemigroup.mem_vars, FreeSemigroup.toList_ofList, mem_zVarList]
theorem five_le_count_kWord (m : ℕ) (z : ZVar m) : 5 ≤ (kWord m).toList.count z := by
  have h1 : 1 ≤ (zVarList m).count z := List.count_pos_iff.mpr (mem_zVarList m z)
  dsimp only [kWord]; simp only [FreeSemigroup.toList_mul, FreeSemigroup.toList_ofList,
    List.count_append]; omega
theorem five_le_length_kWord (m : ℕ) : 5 ≤ (kWord m).length := by
  have h1 := five_le_count_kWord m .a
  have h2 := List.count_le_length (a := ZVar.a) (l := (kWord m).toList)
  rw [FreeSemigroup.length_toList] at h2; omega

/-- Separating quintuple term `K_m`. -/
def kTerm (m : ℕ) : addIdempSemiring.Term (ZVar m) := (kWord m).toTerm
@[simp] theorem wordSupport_kTerm (m : ℕ) : (kTerm m).wordSupport = {kWord m} :=
  Term.wordSupport_toTerm (kWord m)
@[simp] theorem realize_kTerm {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] (m : ℕ) (v : ZVar m → S) :
    (kTerm m).realize v = FreeSemigroup.lift v (kWord m) := FreeSemigroup.realize_toTerm (kWord m) v

/-- Finitary separating identity `δ_m : Q_m ≈ Q_m + K_m` on `2m + 2` variables. -/
noncomputable def deltaFinEq (m : ℕ) : addIdempSemiring.FinEquation :=
  ⟨2 * m + 2, (qTerm m).relabel (ZVar.equivFin m),
    (addTerm (qTerm m) (kTerm m)).relabel (ZVar.equivFin m)⟩
@[simp] theorem deltaFinEq_fst (m : ℕ) : (deltaFinEq m).1 = 2 * m + 2 := rfl
theorem deltaFinEq_lhs (m : ℕ) : (deltaFinEq m).2.1 = (qTerm m).relabel (ZVar.equivFin m) := rfl
theorem deltaFinEq_rhs (m : ℕ) :
    (deltaFinEq m).2.2 = (addTerm (qTerm m) (kTerm m)).relabel (ZVar.equivFin m) := rfl

theorem satisfiesEquation_qTerm_add_kTerm_of_delta
    {S : Type*} [AddIdempSemiring S] [s : addIdempSemiring.Structure S]
    [CompatibleAddIdempSemiring S] {m : ℕ}
    (h : SatisfiesEquation (bundled S) (deltaFinEq m).2.1 (deltaFinEq m).2.2) :
    SatisfiesEquation S (qTerm m) (addTerm (qTerm m) (kTerm m)) := by
  have hS : SatisfiesEquation S (deltaFinEq m).2.1 (deltaFinEq m).2.2 :=
    (satisfiesEquation_iff_of_compatible (s₁ := @toStructure S _) (s₂ := s)).mp h
  intro v
  have h1 := hS (v ∘ (ZVar.equivFin m).symm)
  dsimp only [deltaFinEq] at h1
  rw [Term.realize_relabel, Term.realize_relabel] at h1
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using h1

/-- Short word `s_m = c_{m-1} b_m a` (`m ≥ 1`). -/
def sWord (m : ℕ) (hm : 1 ≤ m) : FreeSemigroup (ZVar m) :=
  FreeSemigroup.ofList [.c ⟨m - 1, by omega⟩, .b (Fin.last m), .a] (by simp)
/-- Short word `t_m = a b_m c_{m-1}` (`m ≥ 1`). -/
def tWord (m : ℕ) (hm : 1 ≤ m) : FreeSemigroup (ZVar m) := wEdge2 m ⟨m - 1, by omega⟩
@[simp] theorem lift_sWord {S : Type*} [Semigroup S] (m : ℕ) (hm : 1 ≤ m) (v : ZVar m → S) :
    FreeSemigroup.lift v (sWord m hm) = v (.c ⟨m - 1, by omega⟩) * v (.b (Fin.last m)) * v .a := by
  rw [sWord, FreeSemigroup.ofList_def]; simp [FreeSemigroup.lift_mk_eq_foldl, mul_assoc]
@[simp] theorem lift_tWord {S : Type*} [Semigroup S] (m : ℕ) (hm : 1 ≤ m) (v : ZVar m → S) :
    FreeSemigroup.lift v (tWord m hm) = v .a * v (.b (Fin.last m)) * v (.c ⟨m - 1, by omega⟩) := by
  rw [tWord, lift_wEdge2]
  exact congrArg (fun k ↦ v .a * v (.b k) * v (.c ⟨m - 1, by omega⟩)) (Fin.ext (by simp; omega))
theorem tWord_mem_qSet {m : ℕ} (hm : 1 ≤ m) : tWord m hm ∈ qSet m := by
  rw [mem_qSet_iff]; exact Or.inr (Or.inr (Or.inr ⟨⟨m - 1, by omega⟩, rfl⟩))

/-- Monomial set `R_m = Q_m \ {t_m}`. -/
def rSet (m : ℕ) (hm : 1 ≤ m) : Finset (FreeSemigroup (ZVar m)) := (qSet m).erase (tWord m hm)
@[simp] theorem mem_rSet_iff {m : ℕ} {hm : 1 ≤ m} {w : FreeSemigroup (ZVar m)} :
    w ∈ rSet m hm ↔ w ≠ tWord m hm ∧ w ∈ qSet m := Finset.mem_erase
theorem wLeftAnchor_ne_tWord {m : ℕ} (hm : 1 ≤ m) : wLeftAnchor m ≠ tWord m hm := fun h ↦ by
  have hl := congrArg FreeSemigroup.length h; simp [wLeftAnchor, tWord, wEdge2] at hl
theorem rSet_nonempty (m : ℕ) (hm : 1 ≤ m) : (rSet m hm).Nonempty :=
  ⟨wLeftAnchor m, Finset.mem_erase.mpr ⟨wLeftAnchor_ne_tWord hm, by simp [qSet]⟩⟩

/-- Deleted sum term `R_m` corresponding to `rSet m hm`. -/
noncomputable def rTerm (m : ℕ) (hm : 1 ≤ m) : addIdempSemiring.Term (ZVar m) :=
  finsetToTerm (rSet m hm) (rSet_nonempty m hm)
@[simp] theorem wordSupport_rTerm {m : ℕ} (hm : 1 ≤ m) : (rTerm m hm).wordSupport = rSet m hm :=
  wordSupport_finsetToTerm (rSet m hm) (rSet_nonempty m hm)
@[simp] theorem realize_rTerm {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S]
    {m : ℕ} (hm : 1 ≤ m) (v : ZVar m → S) :
    (rTerm m hm).realize v = finsetSum (rSet m hm) (rSet_nonempty m hm) (FreeSemigroup.lift v) :=
  realize_finsetToTerm (rSet m hm) (rSet_nonempty m hm) v

/-- Extended short word set `S_m = insert s_m Q_m`. -/
def sSet (m : ℕ) (hm : 1 ≤ m) : Finset (FreeSemigroup (ZVar m)) := insert (sWord m hm) (qSet m)
@[simp] theorem mem_sSet_iff {m : ℕ} {hm : 1 ≤ m} {w : FreeSemigroup (ZVar m)} :
    w ∈ sSet m hm ↔ w = sWord m hm ∨ w ∈ qSet m := Finset.mem_insert

theorem sWord_notMem_qSet {m : ℕ} (hm : 1 ≤ m) : sWord m hm ∉ qSet m := fun h ↦ by
  have ha : (sWord m hm).head = .a := by
    rw [mem_qSet_iff] at h; rcases h with h | h | ⟨i, h⟩ | ⟨i, h⟩ <;> rw [h] <;> rfl
  rw [sWord, FreeSemigroup.ofList_def] at ha; cases ha
theorem sWord_notMem_rSet {m : ℕ} (hm : 1 ≤ m) : sWord m hm ∉ rSet m hm :=
  fun h ↦ sWord_notMem_qSet hm (Finset.mem_of_mem_erase h)
theorem tWord_notMem_rSet {m : ℕ} (hm : 1 ≤ m) : tWord m hm ∉ rSet m hm := Finset.notMem_erase _ _
theorem sWord_ne_tWord {m : ℕ} (hm : 1 ≤ m) : sWord m hm ≠ tWord m hm :=
  fun h ↦ sWord_notMem_qSet hm (h ▸ tWord_mem_qSet hm)
theorem length_mem_sSet_le_four {m : ℕ} {hm : 1 ≤ m} {w : FreeSemigroup (ZVar m)}
    (hw : w ∈ sSet m hm) : w.length ≤ 4 := by
  rw [mem_sSet_iff, mem_qSet_iff] at hw
  rcases hw with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [sWord, wLeftAnchor, wRightAnchor, wEdge1, wEdge2]
theorem a_mem_vars_of_mem_sSet {m : ℕ} {hm : 1 ≤ m} {w : FreeSemigroup (ZVar m)}
    (hw : w ∈ sSet m hm) : ZVar.a ∈ w.vars := by
  rw [mem_sSet_iff, mem_qSet_iff] at hw
  rcases hw with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [sWord, wLeftAnchor, wRightAnchor, wEdge1, wEdge2, FreeSemigroup.mem_vars]

theorem realize_qTerm_eq_rTerm_add_tWord {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S]
    {m : ℕ} (hm : 1 ≤ m) (v : ZVar m → S) :
    (qTerm m).realize v = (rTerm m hm).realize v + (tWord m hm).toTerm.realize v := by
  rw [realize_qTerm, realize_rTerm, FreeSemigroup.realize_toTerm]
  refine natLE_antisymm ((finsetSum_natLE_iff _ _).mpr fun w hw ↦ ?_)
    (add_natLE_iff.mpr ⟨(finsetSum_natLE_iff _ _).mpr fun _ hw ↦
      natLE_finsetSum (qSet_nonempty m) _ (Finset.mem_of_mem_erase hw),
      natLE_finsetSum (qSet_nonempty m) _ (tWord_mem_qSet hm)⟩)
  by_cases hwt : w = tWord m hm
  · subst hwt; exact natLE_add_right _ _
  · exact natLE_trans (natLE_finsetSum (rSet_nonempty m hm) _ (Finset.mem_erase.mpr ⟨hwt, hw⟩))
      (natLE_add_left _ _)

/-! #### Rigidity of the Central Square (`ind:lem:center`) and Global Validity (`ind:lem:global`) -/

private lemma mirrorWordList_getElem? {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < 2 * n) :
    (mirrorWordList n)[k]? = some (if k < n then k else 2 * n - 1 - k) := by
  rw [List.getElem?_eq_getElem (by rw [length_mirrorWordList hn]; exact hk)]
  congr 1; simp only [mirrorWordList_eq_of_pos hn]
  by_cases hkn : k < n
  · rw [List.getElem_append_left (by simp [hkn])]; simp [hkn]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_reverse (by simp; omega)]
    simp only [List.length_range, List.getElem_range, hkn, ↓reduceIte]; omega

private lemma getElem?_append_mid {α : Type*} (a b c : List α) {k : ℕ} (hk : k < b.length) :
    (a ++ b ++ c)[a.length + k]? = some b[k] := by
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    show a.length + k - a.length = k by omega, List.getElem?_append_left hk,
    List.getElem?_eq_getElem hk]

/-- **Lemma `ind:lem:center` (Rigidity of the central square)**: if `n ≥ 2` and nonempty words
`s, t` satisfy `s t^2 s ∈ Fac(m_n)`, then `t = t_n`, `s = t_{n-1}`, and
`s t^2 s = t_{n-1} t_n t_n t_{n-1}`. -/
theorem central_square_of_isSubword_mirrorWord {n : ℕ} (hn : 2 ≤ n)
    {s t : FreeSemigroup ℕ} (hsub : (s * t * t * s).IsSubword (mirrorWord n)) :
    t = FreeSemigroup.of (n - 1) ∧ s = FreeSemigroup.of (n - 2) ∧
      s * t * t * s = FreeSemigroup.of (n - 2) * FreeSemigroup.of (n - 1) *
        FreeSemigroup.of (n - 1) * FreeSemigroup.of (n - 2) := by
  have hn1 : 1 ≤ n := by omega
  rw [FreeSemigroup.isSubword_iff, toList_mirrorWord] at hsub
  simp only [FreeSemigroup.toList_mul] at hsub
  rcases hsub with ⟨p, q, hmw⟩
  let sl := s.toList; let tl := t.toList
  have hhmw : p ++ sl ++ tl ++ tl ++ sl ++ q = mirrorWordList n := by
    simpa only [sl, tl, List.append_assoc] using hmw
  have hlen_all : p.length + sl.length + tl.length + tl.length + sl.length ≤ 2 * n := by
    have := congrArg List.length hhmw; rw [length_mirrorWordList hn1] at this
    simp only [List.length_append] at this; omega
  have hs_pos : 1 ≤ sl.length := Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr s.toList_ne_nil)
  have ht_pos : 1 ≤ tl.length := Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr t.toList_ne_nil)
  let off := p.length; let i := off + sl.length; let j := i + tl.length
  have get_s1 : ∀ k (hk : k < sl.length), (mirrorWordList n)[off + k]? = some sl[k] := fun k hk ↦ by
    rw [← show p ++ sl ++ (tl ++ tl ++ sl ++ q) = mirrorWordList n by
      simpa only [List.append_assoc] using hhmw]; exact getElem?_append_mid p sl _ hk
  have get_t1 : ∀ k (hk : k < tl.length), (mirrorWordList n)[i + k]? = some tl[k] := fun k hk ↦ by
    rw [← show (p ++ sl) ++ tl ++ (tl ++ sl ++ q) = mirrorWordList n by
      simpa only [List.append_assoc] using hhmw]
    simpa only [i, off, List.length_append] using getElem?_append_mid (p ++ sl) tl _ hk
  have get_t2 : ∀ k (hk : k < tl.length), (mirrorWordList n)[j + k]? = some tl[k] := fun k hk ↦ by
    rw [← show (p ++ sl ++ tl) ++ tl ++ (sl ++ q) = mirrorWordList n by
      simpa only [List.append_assoc] using hhmw]
    simpa only [j, i, off, List.length_append, Nat.add_assoc] using
      getElem?_append_mid (p ++ sl ++ tl) tl _ hk
  have get_s2 : ∀ k (hk : k < sl.length),
      (mirrorWordList n)[j + tl.length + k]? = some sl[k] := fun k hk ↦ by
    rw [← hhmw]; simpa only [j, i, off, List.length_append, Nat.add_assoc] using
      getElem?_append_mid (p ++ sl ++ tl ++ tl) sl q hk
  have heq0 : (if i < n then i else 2 * n - 1 - i) = if j < n then j else 2 * n - 1 - j := by
    have h' := (get_t1 0 ht_pos).trans (get_t2 0 ht_pos).symm
    rw [Nat.add_zero, Nat.add_zero, mirrorWordList_getElem? hn1 (by omega),
      mirrorWordList_getElem? hn1 (by omega)] at h'
    exact Option.some.inj h'
  have hij : i < n ∧ n ≤ j ∧ 2 * i + tl.length = 2 * n - 1 := by
    dsimp [j, i] at heq0 ⊢; split_ifs at heq0 <;> omega
  have ht_len : tl.length = 1 := by
    by_contra hne1; have ht2 : 2 ≤ tl.length := by omega
    have heq1 : (if i + 1 < n then i + 1 else 2 * n - 1 - (i + 1)) =
        if j + 1 < n then j + 1 else 2 * n - 1 - (j + 1) := by
      have h' := (get_t1 1 (by omega)).trans (get_t2 1 (by omega)).symm
      rw [mirrorWordList_getElem? hn1 (by omega), mirrorWordList_getElem? hn1 (by omega)] at h'
      exact Option.some.inj h'
    dsimp [j, i] at heq1; split_ifs at heq1 <;> omega
  have ht_eq : t = FreeSemigroup.of (n - 1) := by
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp ht_len
    have h0 := get_t1 0 ht_pos; rw [Nat.add_zero, mirrorWordList_getElem? hn1 (by omega)] at h0
    have h0' := Option.some.inj h0
    simp only [show i < n by omega, ↓reduceIte, hc, List.getElem_singleton] at h0'
    exact FreeSemigroup.toList_injective (by simp [tl, hc, ← h0', show i = n - 1 by omega])
  have heqs : (if off < n then off else 2 * n - 1 - off) =
      if j + tl.length < n then j + tl.length else 2 * n - 1 - (j + tl.length) := by
    have h' := (get_s1 0 hs_pos).trans (get_s2 0 hs_pos).symm
    rw [Nat.add_zero, Nat.add_zero, mirrorWordList_getElem? hn1 (by omega),
      mirrorWordList_getElem? hn1 (by omega)] at h'
    exact Option.some.inj h'
  have hs_len : sl.length = 1 := by dsimp [j, i] at heqs; split_ifs at heqs <;> omega
  have hs_eq : s = FreeSemigroup.of (n - 2) := by
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hs_len
    have h0 := get_s2 0 hs_pos; rw [Nat.add_zero, mirrorWordList_getElem? hn1 (by omega)] at h0
    have h0' := Option.some.inj h0
    simp only [show ¬ j + tl.length < n by omega, ↓reduceIte, hc, List.getElem_singleton] at h0'
    have hsub2 : 2 * n - 1 - (j + tl.length) = n - 2 := by dsimp [j]; omega
    exact FreeSemigroup.toList_injective (by simp [sl, hc, ← h0', hsub2])
  exact ⟨ht_eq, hs_eq, by rw [ht_eq, hs_eq]⟩

/-- Pointwise old-factor collapse of `Q_m` in `A_n` (`n ≥ 2`). -/
theorem qTerm_realize_mirrorWordFlat_eq_zero {m n : ℕ} (hn : 2 ≤ n)
    (g : ZVar m → MirrorWordFlatSemiring n) :
    (qTerm m).realize g = FlatWordSemiring.zero := by
  classical
  have : IsFlatSemiring (MirrorWordFlatSemiring n) := mirrorWordFlat_isFlatSemiring n
  by_contra hne
  have hflat : (qTerm m).realize g ≠ flatZero (MirrorWordFlatSemiring n) := by
    rwa [FlatWordSemiring.flatZero_eq ⟨mirrorWord n, Set.mem_singleton _⟩,
      ← FlatWordSemiring.zero_eq]
  have hmem_eq : ∀ w ∈ qSet m, FreeSemigroup.lift g w = (qTerm m).realize g := fun w hw ↦
    eq_of_add_ne_flatZero (by
      rw [natLE_iff.mp (by rw [realize_qTerm]; exact natLE_finsetSum (qSet_nonempty m) _ hw)]
      exact hflat)
  have hleft_ne : FreeSemigroup.lift g (wLeftAnchor m) ≠ FlatWordSemiring.zero :=
    (hmem_eq (wLeftAnchor m) (by simp [qSet])).symm ▸ hne
  have hleft_eq : FreeSemigroup.lift g (wLeftAnchor m) = g .a * g (.b 0) * g (.b 0) * g .a :=
    lift_wLeftAnchor m g
  rcases ha : g .a with _ | ⟨sa, hsa⟩
  · rw [ha, FlatWordSemiring.zero_eq, zero_mul, zero_mul, zero_mul,
      ← FlatWordSemiring.zero_eq] at hleft_eq; exact hleft_ne hleft_eq
  · rcases hb0 : g (.b 0) with _ | ⟨sb, hsb⟩
    · rw [hb0, FlatWordSemiring.zero_eq, mul_zero, zero_mul,
        ← FlatWordSemiring.zero_eq] at hleft_eq; exact hleft_ne hleft_eq
    · have hsub : (sa * sb * sb * sa).IsSubword (mirrorWord n) := by
        by_contra hn_sub
        have hn' : sa * sb * sb * sa ∉ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ)) :=
          fun ⟨w, hw, hs⟩ ↦ hn_sub (Set.mem_singleton_iff.mp hw ▸ hs)
        apply hleft_ne; rw [hleft_eq, ha, hb0]
        by_cases h1 : sa * sb ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))
        · rw [FlatWordSemiring.mul_word_word_of_mem hsa hsb h1]
          by_cases h2 : sa * sb * sb ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))
          · rw [FlatWordSemiring.mul_word_word_of_mem h1 hsb h2,
              FlatWordSemiring.mul_word_word_of_notMem h2 hsa hn', FlatWordSemiring.zero_eq]
          · rw [FlatWordSemiring.mul_word_word_of_notMem h1 hsb h2, zero_mul,
              FlatWordSemiring.zero_eq]
        · rw [FlatWordSemiring.mul_word_word_of_notMem hsa hsb h1, zero_mul, zero_mul,
            FlatWordSemiring.zero_eq]
      obtain ⟨hsb_eq, _, _⟩ := central_square_of_isSubword_mirrorWord hn hsub
      have hlr : g .a * (g (.b 0) * g (.b 0)) * g .a = g .a * g (.b (Fin.last m)) * g .a := by
        have h1 := hmem_eq (wLeftAnchor m) (by simp [qSet]); rw [hleft_eq] at h1
        have h2 := hmem_eq (wRightAnchor m) (by simp [qSet]); rw [lift_wRightAnchor] at h2
        simpa [mul_assoc] using h1.trans h2.symm
      have hne_f : g .a * (g (.b 0) * g (.b 0)) * g .a ≠ flatZero (MirrorWordFlatSemiring n) := by
        rw [FlatWordSemiring.flatZero_eq ⟨mirrorWord n, Set.mem_singleton _⟩,
          ← FlatWordSemiring.zero_eq]; simpa [mul_assoc, hleft_eq] using hleft_ne
      have hbm_eq : g (.b 0) * g (.b 0) = g (.b (Fin.last m)) :=
        mul_left_cancel_of_ne_flatZero (mul_right_cancel_of_ne_flatZero hlr hne_f)
          fun hz ↦ hne_f (by rw [hz, flatZero_mul])
      have hstep : ∀ i : Fin m, g (.b i.castSucc) = g (.b i.succ) := fun i ↦ by
        have he1 := (lift_wEdge1 m i g).symm.trans (hmem_eq (wEdge1 m i) (by simp [qSet]))
        have he2 := (lift_wEdge2 m i g).symm.trans (hmem_eq (wEdge2 m i) (by simp [qSet]))
        exact mul_left_cancel_of_ne_flatZero
          (mul_right_cancel_of_ne_flatZero (he1.trans he2.symm) (he1 ▸ hflat))
          fun hz ↦ hflat (by rw [← he1, hz, flatZero_mul])
      have hchain : ∀ k (hk : k ≤ m), g (.b 0) = g (.b ⟨k, by omega⟩) := fun k hk ↦ by
        induction k with
        | zero => rfl
        | succ k ih => exact (ih (by omega)).trans (hstep ⟨k, by omega⟩)
      have hfin : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [← hfin, ← hchain m le_rfl, hb0] at hbm_eq
      have hsq_mem : sb * sb ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ)) :=
        ⟨mirrorWord n, Set.mem_singleton _, by
          rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_mul]
          rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_mul, FreeSemigroup.toList_mul,
            FreeSemigroup.toList_mul] at hsub
          exact List.IsInfix.trans ⟨sa.toList, sa.toList, by simp [List.append_assoc]⟩ hsub⟩
      rw [FlatWordSemiring.mul_word_word_of_mem hsb hsb hsq_mem,
        FlatWordSemiring.word_inj] at hbm_eq
      have hlen := congrArg FreeSemigroup.length hbm_eq
      rw [FreeSemigroup.length_mul, hsb_eq, FreeSemigroup.length_of] at hlen; omega

/-- **Lemma `ind:lem:global` (Global validity)**: for every `m ≥ 2`, `delta_m : Q_m ≈ Q_m + K_m`
holds throughout `W_∞`. -/
theorem satisfiesEquation_delta_varietyWInf {m : ℕ} (_hm : 2 ≤ m) :
    ∀ A ∈ varietyWInf, SatisfiesEquation A (deltaFinEq m).2.1 (deltaFinEq m).2.2 := by
  rw [mem_varietyWInf_iff_forall]; intro k v; dsimp only [deltaFinEq] at v ⊢
  rw [Term.realize_relabel, Term.realize_relabel, realize_addTerm]
  let w := v ∘ ZVar.equivFin m
  change (qTerm m).realize w = (qTerm m).realize w + (kTerm m).realize w
  by_cases hzero : ∃ z : ZVar m, w z = ZeroAdjunction.zero
  · obtain ⟨z, hz⟩ := hzero
    have hkz : FreeSemigroup.lift w (kWord m) = ZeroAdjunction.zero :=
      (zeroAdjunction_lift_eq_zero_iff w (kWord m)).mpr ⟨z, FreeSemigroup.mem_vars.mp (by simp), hz⟩
    rw [kTerm, FreeSemigroup.realize_toTerm, hkz, ZeroAdjunction.add_zero]
  · push Not at hzero
    have hof : ∀ z : ZVar m, ∃ x : MirrorWordFlatSemiring (k + 2), w z = ZeroAdjunction.of x :=
      fun z ↦ match h : w z with | .zero => False.elim (hzero z h) | .of x => ⟨x, rfl⟩
    choose g hg using hof
    have hk_zero : FreeSemigroup.lift g (kWord m) = FlatWordSemiring.zero :=
      lift_mirrorWordFlat_eq_zero_of_three_le_count (by omega : 1 ≤ k + 2) g (kWord m)
        (a := ZVar.a) (by have := five_le_count_kWord m .a; omega)
    rw [show w = ZeroAdjunction.of ∘ g from funext hg, zeroAdjunction_realize_of_comp,
      qTerm_realize_mirrorWordFlat_eq_zero (by omega : 2 ≤ k + 2) g,
      kTerm, FreeSemigroup.realize_toTerm, zeroAdjunction_lift_of_comp, hk_zero,
      ZeroAdjunction.of_add_of, add_self]

/-! #### `Â_2`-Words, Deletion (`ind:lem:deletion`), and Exchange (`ind:lem:exchange`) -/

private lemma toList_mirrorWord2 : (mirrorWord 2).toList = [0, 1, 1, 0] := by
  simp [toList_mirrorWord, mirrorWordList_eq_of_pos (by decide : 1 ≤ 2), List.range_succ]

/-- Subword element of `A_2` from `l <:+: [0, 1, 1, 0]`. -/
def flatWord2 (l : List ℕ) (hne : l ≠ []) (hsub : l <:+: [0, 1, 1, 0]) :
    MirrorWordFlatSemiring 2 :=
  FlatWordSemiring.word (FreeSemigroup.ofList l hne)
    ⟨mirrorWord 2, Set.mem_singleton _, by
      rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_ofList, toList_mirrorWord2]; exact hsub⟩

/-- Non-top old element of `Â_2` from `l <:+: [0, 1, 1, 0]`. -/
def hatWord2 (l : List ℕ) (hne : l ≠ []) (hsub : l <:+: [0, 1, 1, 0]) :
    HatMirrorWordSemiring 2 := ZeroAdjunction.of (flatWord2 l hne hsub)

@[simp] theorem hatWord2_inj {l₁ l₂ : List ℕ} {h₁ : l₁ ≠ []} {s₁ : l₁ <:+: [0, 1, 1, 0]}
    {h₂ : l₂ ≠ []} {s₂ : l₂ <:+: [0, 1, 1, 0]} :
    hatWord2 l₁ h₁ s₁ = hatWord2 l₂ h₂ s₂ ↔ l₁ = l₂ :=
  ⟨fun h ↦ by
    simpa [flatWord2] using
      congrArg FreeSemigroup.toList (FlatWordSemiring.word_inj.mp (zeroAdjunction_of_injective h)),
    fun h ↦ by subst h; rfl⟩
theorem hatWord2_ne_zero {l : List ℕ} {hne : l ≠ []} {hsub : l <:+: [0, 1, 1, 0]} :
    hatWord2 l hne hsub ≠ ZeroAdjunction.zero := ZeroAdjunction.of_ne_zero _
theorem hatWord2_ne_hatTop {l : List ℕ} {hne : l ≠ []} {hsub : l <:+: [0, 1, 1, 0]} :
    hatWord2 l hne hsub ≠ hatTop 2 := hatWord_ne_hatTop _ _

theorem hatWord2_mul_eq {l₁ l₂ : List ℕ} {h₁ : l₁ ≠ []} {s₁ : l₁ <:+: [0, 1, 1, 0]}
    {h₂ : l₂ ≠ []} {s₂ : l₂ <:+: [0, 1, 1, 0]} :
    hatWord2 l₁ h₁ s₁ * hatWord2 l₂ h₂ s₂ =
      @dite _ ((l₁ ++ l₂) <:+: [0, 1, 1, 0]) (Classical.propDecidable _)
        (fun h ↦ hatWord2 (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil h₁ l₂) h)
        (fun _ ↦ hatTop 2) := by
  classical
  let w₁ := FreeSemigroup.ofList l₁ h₁; let w₂ := FreeSemigroup.ofList l₂ h₂
  have hw1 : w₁ ∈ wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) :=
    ⟨mirrorWord 2, Set.mem_singleton _, by
      rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_ofList, toList_mirrorWord2]; exact s₁⟩
  have hw2 : w₂ ∈ wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) :=
    ⟨mirrorWord 2, Set.mem_singleton _, by
      rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_ofList, toList_mirrorWord2]; exact s₂⟩
  have hm_iff : w₁ * w₂ ∈ wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) ↔
      (l₁ ++ l₂) <:+: [0, 1, 1, 0] := by
    rw [mem_wordSubwords_iff]; simp only [Set.mem_singleton_iff, exists_eq_left]
    rw [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_mul, FreeSemigroup.toList_ofList,
      FreeSemigroup.toList_ofList, toList_mirrorWord2]
  rw [hatWord2, hatWord2, ZeroAdjunction.of_mul_of]
  change ZeroAdjunction.of (FlatWordSemiring.word w₁ hw1 * FlatWordSemiring.word w₂ hw2) = _
  by_cases h : (l₁ ++ l₂) <:+: [0, 1, 1, 0]
  · simp only [h, ↓reduceDIte, FlatWordSemiring.mul_word_word_of_mem hw1 hw2 (hm_iff.mpr h)]
    exact congrArg ZeroAdjunction.of (FlatWordSemiring.word_inj.mpr
      (FreeSemigroup.toList_injective (by simp [w₁, w₂])))
  · simp only [h, ↓reduceDIte]
    rw [FlatWordSemiring.mul_word_word_of_notMem hw1 hw2 (fun h' ↦ h (hm_iff.mp h')),
      ← FlatWordSemiring.zero_eq, ← hatTop_def]

/-- Canonical letter `a` (`[0]`) in `Â_2`. -/
def word2a : HatMirrorWordSemiring 2 := hatWord2 [0] (by simp) (by decide)
/-- Canonical letter `b` (`[1]`) in `Â_2`. -/
def word2b : HatMirrorWordSemiring 2 := hatWord2 [1] (by simp) (by decide)
/-- Canonical word `bb` (`[1, 1]`) in `Â_2`. -/
def word2bb : HatMirrorWordSemiring 2 := hatWord2 [1, 1] (by simp) (by decide)
/-- Canonical word `ba` (`[1, 0]`) in `Â_2`. -/
def word2ba : HatMirrorWordSemiring 2 := hatWord2 [1, 0] (by simp) (by decide)
/-- Canonical central word `abba` (`[0, 1, 1, 0]`) in `Â_2`. -/
def word2abba : HatMirrorWordSemiring 2 := hatWord2 [0, 1, 1, 0] (by simp) (by decide)

theorem word2abba_eq : word2abba = hatWord2 [0, 1, 1, 0] (by simp) (by decide) := rfl
theorem word2_abba_mul : word2a * word2b * word2b * word2a = word2abba := by
  simp only [word2a, word2b, word2abba, hatWord2_mul_eq, List.cons_append, List.nil_append,
    show ([0, 1] : List ℕ) <:+: [0, 1, 1, 0] by decide,
    show ([0, 1, 1] : List ℕ) <:+: [0, 1, 1, 0] by decide,
    show ([0, 1, 1, 0] : List ℕ) <:+: [0, 1, 1, 0] by decide, ↓reduceDIte]
theorem word2_abb_a_mul : word2a * word2bb * word2a = word2abba := by
  simp only [word2a, word2bb, word2abba, hatWord2_mul_eq, List.cons_append, List.nil_append,
    show ([0, 1, 1] : List ℕ) <:+: [0, 1, 1, 0] by decide,
    show ([0, 1, 1, 0] : List ℕ) <:+: [0, 1, 1, 0] by decide, ↓reduceDIte]
theorem word2_ab_ba_mul : word2a * word2b * word2ba = word2abba := by
  simp only [word2a, word2b, word2ba, word2abba, hatWord2_mul_eq, List.cons_append,
    List.nil_append, show ([0, 1] : List ℕ) <:+: [0, 1, 1, 0] by decide,
    show ([0, 1, 1, 0] : List ℕ) <:+: [0, 1, 1, 0] by decide, ↓reduceDIte]
theorem word2_aba_eq_top : word2a * word2b * word2a = hatTop 2 := by
  simp only [word2a, word2b, hatWord2_mul_eq, List.cons_append, List.nil_append,
    show ([0, 1] : List ℕ) <:+: [0, 1, 1, 0] by decide,
    show ¬ ([0, 1, 0] : List ℕ) <:+: [0, 1, 1, 0] by decide, ↓reduceDIte]
theorem word2_abbb_eq_top : word2a * word2bb * word2b = hatTop 2 := by
  simp only [word2a, word2bb, word2b, hatWord2_mul_eq, List.cons_append, List.nil_append,
    show ([0, 1, 1] : List ℕ) <:+: [0, 1, 1, 0] by decide,
    show ¬ ([0, 1, 1, 1] : List ℕ) <:+: [0, 1, 1, 0] by decide, ↓reduceDIte]

theorem flatMap_ne_nil_of_ne_nil {α β : Type*} (u : α → List β)
    (hne : ∀ x, u x ≠ []) (w : FreeSemigroup α) : w.toList.flatMap u ≠ [] := fun hn ↦ by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ w.toList_ne_nil
  have hm : (u x).head (hne x) ∈ w.toList.flatMap u :=
    List.mem_flatMap.mpr ⟨x, hx, List.head_mem (hne x)⟩
  rw [hn] at hm; cases hm

theorem lift_hatWord2_eq {α : Type*} (u : α → List ℕ)
    (hne : ∀ x, u x ≠ []) (hsub : ∀ x, u x <:+: [0, 1, 1, 0]) (w : FreeSemigroup α) :
    let l := w.toList.flatMap u
    FreeSemigroup.lift (fun x ↦ hatWord2 (u x) (hne x) (hsub x)) w =
      if h : l <:+: [0, 1, 1, 0] then hatWord2 l (flatMap_ne_nil_of_ne_nil u hne w) h
      else hatTop 2 := by
  classical induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    dsimp only; rw [FreeSemigroup.lift_of]; split_ifs with h
    · exact hatWord2_inj.mpr (by simp)
    · exact (h (by simpa using hsub a)).elim
  | ih2 a w _ ih =>
    dsimp only at ih ⊢
    have hl : (FreeSemigroup.of a * w).toList.flatMap u = u a ++ w.toList.flatMap u := by simp
    rw [map_mul, FreeSemigroup.lift_of, ih]
    by_cases hw : w.toList.flatMap u <:+: [0, 1, 1, 0]
    · simp only [hw, ↓reduceDIte, hatWord2_mul_eq]
      split_ifs with h1 h2 h2
      · exact hatWord2_inj.mpr hl.symm
      · exact (h2 (hl ▸ h1)).elim
      · exact (h1 (hl.symm ▸ h2)).elim
      · rfl
    · have haw : ¬ (FreeSemigroup.of a * w).toList.flatMap u <:+: [0, 1, 1, 0] := by
        rw [hl]; exact fun h ↦ hw (List.IsInfix.trans ⟨u a, [], by simp⟩ h)
      simp only [hw, haw, ↓reduceDIte]; rw [hatWord2, of_mul_hatTop]

theorem hatMirrorWord_natLE_hatWord_iff {n : ℕ} {x : HatMirrorWordSemiring n}
    {w : FreeSemigroup ℕ} {hw : w ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))} :
    natLE x (hatWord w hw) ↔ x = ZeroAdjunction.zero ∨ x = hatWord w hw := by
  cases x with
  | zero => exact iff_of_true (zeroAdjunction_natLE_zero _) (Or.inl rfl)
  | of y =>
    rw [zeroAdjunction_natLE_of_iff, natLE_iff, ZeroAdjunction.of_inj]
    by_cases hy : y = FlatWordSemiring.word w hw
    · subst hy; simp
    · rw [FlatWordSemiring.add_eq_of_ne hy]
      exact iff_of_false (FlatWordSemiring.word_ne_zero w hw).symm
        (fun h ↦ h.elim (fun h ↦ by cases h) hy)

/-- Underlying `Â_2` factor word list assigned by `theta_x` off the deleted vertex `x`. -/
def thetaDelList {m : ℕ} (x : ZVar m) : ZVar m → List ℕ
  | .a => [0]
  | z@(.b _) => if z.pathPos < x.pathPos then [1] else [1, 1]
  | z@(.c _) => if z.pathPos < x.pathPos then [1, 0] else [0]

@[simp] theorem thetaDelList_a {m : ℕ} (x : ZVar m) : thetaDelList x .a = [0] := rfl
theorem thetaDelList_b_lt {m : ℕ} {x : ZVar m} {i : Fin (m + 1)} (h : 2 * i.1 < x.pathPos) :
    thetaDelList x (.b i) = [1] := by
  have h' : (ZVar.b i).pathPos < x.pathPos := h; simp only [thetaDelList, h', ↓reduceIte]
theorem thetaDelList_b_ge {m : ℕ} {x : ZVar m} {i : Fin (m + 1)} (h : x.pathPos ≤ 2 * i.1) :
    thetaDelList x (.b i) = [1, 1] := by
  have h' : ¬ (ZVar.b i).pathPos < x.pathPos := by change ¬ 2 * i.1 < x.pathPos; omega
  simp only [thetaDelList, h', ↓reduceIte]
theorem thetaDelList_c_lt {m : ℕ} {x : ZVar m} {j : Fin m} (h : 2 * j.1 + 1 < x.pathPos) :
    thetaDelList x (.c j) = [1, 0] := by
  have h' : (ZVar.c j).pathPos < x.pathPos := h; simp only [thetaDelList, h', ↓reduceIte]
theorem thetaDelList_c_ge {m : ℕ} {x : ZVar m} {j : Fin m} (h : x.pathPos ≤ 2 * j.1 + 1) :
    thetaDelList x (.c j) = [0] := by
  have h' : ¬ (ZVar.c j).pathPos < x.pathPos := by change ¬ 2 * j.1 + 1 < x.pathPos; omega
  simp only [thetaDelList, h', ↓reduceIte]

theorem thetaDelList_ne_nil {m : ℕ} (x z : ZVar m) : thetaDelList x z ≠ [] := by
  cases z <;> [simp; skip; skip] <;> dsimp [thetaDelList] <;> split_ifs <;> simp
theorem thetaDelList_infix {m : ℕ} (x z : ZVar m) : thetaDelList x z <:+: [0, 1, 1, 0] := by
  cases z with
  | a => exact ⟨[], [1, 1, 0], rfl⟩
  | b _ => dsimp [thetaDelList]; split_ifs <;> [exact ⟨[0], [1, 0], rfl⟩; exact ⟨[0], [0], rfl⟩]
  | c _ => dsimp [thetaDelList]; split_ifs <;> [exact ⟨[0, 1], [], rfl⟩; exact ⟨[], [1, 1, 0], rfl⟩]

/-- Deletion assignment `theta_x : Z_m → Â_2` for `x ∈ P_m` (`§3.2`). -/
noncomputable def thetaDel {m : ℕ} (x z : ZVar m) : HatMirrorWordSemiring 2 :=
  if z = x then ZeroAdjunction.zero
  else hatWord2 (thetaDelList x z) (thetaDelList_ne_nil x z) (thetaDelList_infix x z)

@[simp] theorem thetaDel_self {m : ℕ} (x : ZVar m) : thetaDel x x = ZeroAdjunction.zero := by
  simp [thetaDel]
theorem thetaDel_ne {m : ℕ} {x z : ZVar m} (h : z ≠ x) :
    thetaDel x z = hatWord2 (thetaDelList x z) (thetaDelList_ne_nil x z) (thetaDelList_infix x z) :=
  by simp [thetaDel, h]

private lemma freeSemigroup_lift_congr {α M : Type*} [Semigroup M] {f g : α → M}
    {w : FreeSemigroup α} (h : ∀ a ∈ w.toList, f a = g a) :
    FreeSemigroup.lift f w = FreeSemigroup.lift g w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => rw [FreeSemigroup.lift_of, FreeSemigroup.lift_of]; exact h a (by simp)
  | ih2 a w _ ih =>
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
      h a (by simp [FreeSemigroup.toList_mul]),
      ih fun b hb ↦ h b (by simp [FreeSemigroup.toList_mul, hb])]

theorem lift_thetaDel_eq_of_notMem {m : ℕ} {x : ZVar m} {w : FreeSemigroup (ZVar m)}
    (hx : x ∉ w.vars) :
    FreeSemigroup.lift (thetaDel x) w =
      if h : w.toList.flatMap (thetaDelList x) <:+: [0, 1, 1, 0] then
        hatWord2 (w.toList.flatMap (thetaDelList x))
          (flatMap_ne_nil_of_ne_nil (thetaDelList x) (thetaDelList_ne_nil x) w) h
      else hatTop 2 := by
  have hcon : FreeSemigroup.lift (thetaDel x) w = FreeSemigroup.lift
      (fun z ↦ hatWord2 (thetaDelList x z) (thetaDelList_ne_nil x z) (thetaDelList_infix x z))
      w := freeSemigroup_lift_congr fun z hz ↦
    thetaDel_ne (fun h ↦ hx (FreeSemigroup.mem_vars.mpr (h ▸ hz)))
  rw [hcon]; exact lift_hatWord2_eq (thetaDelList x) _ _ w

private lemma pathPos_gt_zero {m : ℕ} {x : ZVar m} (ha : x ≠ .a) (hb : x ≠ .b 0) :
    0 < x.pathPos := by
  cases x with
  | a => exact (ha rfl).elim
  | b j =>
    have hj : j.1 ≠ 0 := fun h ↦ hb (congrArg ZVar.b (Fin.ext h))
    rw [ZVar.pathPos]; omega
  | c j => rw [ZVar.pathPos]; omega

private lemma pathPos_le_last {m : ℕ} {x : ZVar m} (hb : x ≠ .b (Fin.last m)) :
    x.pathPos ≤ 2 * (Fin.last m).1 := by
  cases x with
  | a => rw [ZVar.pathPos]; omega
  | b j =>
    have hne : j.1 ≠ m := fun h ↦ hb (congrArg ZVar.b (Fin.ext (by simp [Fin.val_last, h])))
    rw [ZVar.pathPos, Fin.val_last]; omega
  | c j => rw [ZVar.pathPos, Fin.val_last]; omega

private lemma flatMap_thetaDelList_sSet {m : ℕ} {hm : 1 ≤ m} {x : ZVar m} (hxa : x ≠ .a)
    {v : FreeSemigroup (ZVar m)} (hv : v ∈ sSet m hm) (hxv : x ∉ v.vars) :
    v.toList.flatMap (thetaDelList x) = [0, 1, 1, 0] := by
  have hnot : ∀ z : ZVar m, z ∈ v.toList → x ≠ z :=
    fun z hz h ↦ hxv (FreeSemigroup.mem_vars.mpr (h ▸ hz))
  have hadj : ∀ (b : Fin (m + 1)) (c : Fin m), (b.1 = c.1 ∨ b.1 = c.1 + 1) →
      x ≠ .b b → x ≠ .c c → (x.pathPos ≤ 2 * b.1 ∧ x.pathPos ≤ 2 * c.1 + 1) ∨
        (2 * b.1 < x.pathPos ∧ 2 * c.1 + 1 < x.pathPos) := fun b c hbc hxb hxc ↦ by
    cases x with
    | a => exact (hxa rfl).elim
    | b j => have : j.1 ≠ b.1 := fun h ↦ hxb (congrArg ZVar.b (Fin.ext h))
             rw [ZVar.pathPos]; rcases hbc with h | h <;> omega
    | c j => have : j.1 ≠ c.1 := fun h ↦ hxc (congrArg ZVar.c (Fin.ext h))
             rw [ZVar.pathPos]; rcases hbc with h | h <;> omega
  rw [mem_sSet_iff, mem_qSet_iff] at hv
  rcases hv with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hb := pathPos_le_last (hnot (.b (Fin.last m)) (by simp [sWord]))
    have hc : x.pathPos ≤ 2 * (⟨m - 1, by omega⟩ : Fin m).1 + 1 := by
      cases x with
      | a => exact (hxa rfl).elim
      | b j =>
        have hj : j.1 ≠ m := fun h ↦ hnot (.b (Fin.last m)) (by simp [sWord])
          (congrArg ZVar.b (Fin.ext (by simp [Fin.val_last, h])))
        rw [ZVar.pathPos]; dsimp only; omega
      | c j =>
        have hj : j.1 ≠ m - 1 := fun h ↦
          hnot (.c ⟨m - 1, by omega⟩) (by simp [sWord]) (congrArg ZVar.c (Fin.ext h))
        rw [ZVar.pathPos]; dsimp only; omega
    simp [sWord, thetaDelList_c_ge hc, thetaDelList_b_ge hb]
  · have h0 : 2 * (0 : Fin (m + 1)).1 < x.pathPos := by
      simpa using pathPos_gt_zero hxa (hnot (.b 0) (by simp [wLeftAnchor]))
    simp [wLeftAnchor, thetaDelList_b_lt h0]
  · have hb := pathPos_le_last (hnot (.b (Fin.last m)) (by simp [wRightAnchor]))
    simp [wRightAnchor, thetaDelList_b_ge hb]
  · rcases hadj i.castSucc i (Or.inl rfl) (hnot _ (by simp [wEdge1]))
        (hnot _ (by simp [wEdge1])) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · simp [wEdge1, thetaDelList_b_ge hb, thetaDelList_c_ge hc]
    · simp [wEdge1, thetaDelList_b_lt hb, thetaDelList_c_lt hc]
  · rcases hadj i.succ i (Or.inr rfl) (hnot _ (by simp [wEdge2]))
        (hnot _ (by simp [wEdge2])) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · simp [wEdge2, thetaDelList_b_ge hb, thetaDelList_c_ge hc]
    · simp [wEdge2, thetaDelList_b_lt hb, thetaDelList_c_lt hc]

/-- **Lemma `ind:lem:deletion` (Deletion assignment)**: for every `x ∈ P_m` (`x ≠ a`) and
`v ∈ S_m`, `theta_x(v) = 0` if `x ∈ c(v)` and `abba` if `x ∉ c(v)`, and `theta_x(Q_m) = abba`. -/
theorem deletion_lift_mem_sSet {m : ℕ} (hm : 1 ≤ m) {x : ZVar m} (hxa : x ≠ .a)
    {v : FreeSemigroup (ZVar m)} (hv : v ∈ sSet m hm) :
    FreeSemigroup.lift (thetaDel x) v =
      if x ∈ v.vars then ZeroAdjunction.zero else word2abba := by
  by_cases hxv : x ∈ v.vars
  · simp only [hxv, ↓reduceIte]
    exact (zeroAdjunction_lift_eq_zero_iff (thetaDel x) v).mpr
      ⟨x, FreeSemigroup.mem_vars.mp hxv, thetaDel_self x⟩
  · simp only [hxv, ↓reduceIte, lift_thetaDel_eq_of_notMem hxv]
    have hflat := flatMap_thetaDelList_sSet hxa hv hxv
    split_ifs with h
    · rw [word2abba_eq]; exact hatWord2_inj.mpr hflat
    · exact (h ⟨[], [], by simp [hflat]⟩).elim

theorem deletion_qTerm {m : ℕ} (hm : 1 ≤ m) {x : ZVar m} (hxa : x ≠ .a) :
    (qTerm m).realize (thetaDel x) = word2abba := by
  rw [realize_qTerm]
  refine natLE_antisymm ((finsetSum_natLE_iff _ _).mpr fun v hv ↦ ?_) ?_
  · rw [deletion_lift_mem_sSet hm hxa (Finset.mem_insert_of_mem hv)]
    split_ifs <;> [exact zeroAdjunction_natLE_zero _; exact natLE_refl _]
  · by_cases hxb0 : x = .b 0
    · have hnot : x ∉ (wRightAnchor m).vars := fun h ↦ by
        subst hxb0; simp only [wRightAnchor, FreeSemigroup.mem_vars, FreeSemigroup.toList_ofList,
          List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> try cases h
        have := congrArg Fin.val (ZVar.b.inj h); simp [Fin.val_last] at this; omega
      have hv := deletion_lift_mem_sSet hm hxa
        (Finset.mem_insert_of_mem (by simp [qSet] : wRightAnchor m ∈ qSet m))
      simp only [hnot, ↓reduceIte] at hv
      exact hv ▸ natLE_finsetSum (qSet_nonempty m) _ (by simp [qSet])
    · have hnot : x ∉ (wLeftAnchor m).vars := fun h ↦ by
        simp only [wLeftAnchor, FreeSemigroup.mem_vars, FreeSemigroup.toList_ofList,
          List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h <;> [exact hxa h; exact hxb0 h; exact hxb0 h; exact hxa h]
      have hv := deletion_lift_mem_sSet hm hxa
        (Finset.mem_insert_of_mem (by simp [qSet] : wLeftAnchor m ∈ qSet m))
      simp only [hnot, ↓reduceIte] at hv
      exact hv ▸ natLE_finsetSum (qSet_nonempty m) _ (by simp [qSet])

private lemma mirrorWord2_sandwich {u v : FreeSemigroup ℕ}
    (hsub : (u * v * u).IsSubword (mirrorWord 2)) :
    u = FreeSemigroup.of 0 ∧ v = FreeSemigroup.ofList [1, 1] (by simp) := by
  rw [FreeSemigroup.isSubword_iff, toList_mirrorWord2, FreeSemigroup.toList_mul,
    FreeSemigroup.toList_mul] at hsub
  obtain ⟨l, r, hlr⟩ := hsub
  have hu_pos := List.length_pos_iff_ne_nil.mpr u.toList_ne_nil
  have hv_pos := List.length_pos_iff_ne_nil.mpr v.toList_ne_nil
  have hlen := congrArg List.length hlr
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (show u.toList.length = 1 by omega)
  rw [ha] at hlr hlen
  rcases hv_eq : v.toList with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · exact absurd hv_eq v.toList_ne_nil
  · exfalso; rcases l with _ | ⟨_, _ | _⟩ <;> rcases r with _ | ⟨_, _ | _⟩ <;>
      simp_all [List.length_cons] <;> omega
  · rw [hv_eq] at hlen
    have hl0 : l = [] := List.length_eq_zero_iff.mp (by simp at hlen; omega)
    have hr0 : r = [] := List.length_eq_zero_iff.mp (by simp at hlen; omega)
    subst hl0 hr0; rw [hv_eq] at hlr
    simp only [List.nil_append, List.append_nil, List.cons_append, List.cons.injEq] at hlr
    exact ⟨FreeSemigroup.toList_injective (by simp [ha, hlr.1]),
      FreeSemigroup.toList_injective (by simp [hv_eq, hlr.2.1, hlr.2.2.1])⟩
  · rw [hv_eq] at hlen; simp [List.length_cons] at hlen; omega

private lemma mirrorWord2_infix_four {l : List ℕ} (h : l <:+: [0, 1, 1, 0]) (hl : 4 ≤ l.length) :
    l = [0, 1, 1, 0] := by
  obtain ⟨p, q, hpq⟩ := h; have hlen := congrArg List.length hpq
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hp0 : p = [] := List.length_eq_zero_iff.mp (by omega)
  have hq0 : q = [] := List.length_eq_zero_iff.mp (by omega)
  subst hp0 hq0; simpa using hpq

/-- **Lemma `ind:lem:exchange` (Three-variable exchange)**: `Â_2 ⊨ x y x + x y z ≈ x y x + z y x`,
and consequently `Â_2 ⊨ R_m + t_m ≈ R_m + t_m + s_m ≈ R_m + s_m` (`m ≥ 1`). -/
theorem hatMirrorWord2_exchange (x y z : HatMirrorWordSemiring 2) :
    x * y * x + x * y * z = x * y * x + z * y * x := by
  cases x with | zero => simp | of fx =>
  cases y with | zero => simp | of fy =>
  cases z with | zero => simp | of fz =>
  simp only [ZeroAdjunction.of_mul_of, ZeroAdjunction.of_add_of, ZeroAdjunction.of_inj]
  have h0_add : ∀ a : MirrorWordFlatSemiring 2, 0 + a = 0 := fun a ↦ by
    by_cases ha : a = 0
    · rw [ha, add_self]
    · exact FlatWordSemiring.add_eq_of_ne (Ne.symm ha)
  have h_add_0 : ∀ a : MirrorWordFlatSemiring 2, a + 0 = 0 := fun a ↦
    (add_comm a 0).trans (h0_add a)
  by_cases h0 : fx * fy * fx = 0
  · rw [h0, h0_add, h0_add]
  · cases fx with
    | zero => exact False.elim (h0 (by simp [FlatWordSemiring.zero_eq]))
    | word ux hux => cases fy with
      | zero => exact False.elim (h0 (by simp [FlatWordSemiring.zero_eq]))
      | word uy huy =>
        have hsub : ux * uy * ux ∈ wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) := by
          by_contra hn; apply h0
          by_cases h12 : ux * uy ∈ wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ))
          · rw [FlatWordSemiring.mul_word_word_of_mem hux huy h12,
              FlatWordSemiring.mul_word_word_of_notMem h12 hux hn]
          · rw [FlatWordSemiring.mul_word_word_of_notMem hux huy h12, zero_mul]
        have hsub' : (ux * uy * ux).IsSubword (mirrorWord 2) := by
          rcases hsub with ⟨w, hw, hs⟩; rw [Set.mem_singleton_iff] at hw; exact hw ▸ hs
        obtain ⟨rfl, rfl⟩ := mirrorWord2_sandwich hsub'
        have hu2 : FreeSemigroup.of 0 * FreeSemigroup.ofList [1, 1] (by simp) ∈
            wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) :=
          ⟨mirrorWord 2, Set.mem_singleton _, by
            rw [FreeSemigroup.isSubword_iff, toList_mirrorWord2]; exact ⟨[], [0], rfl⟩⟩
        have h23 : FreeSemigroup.ofList [1, 1] (by simp) * FreeSemigroup.of 0 ∈
            wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) :=
          ⟨mirrorWord 2, Set.mem_singleton _, by
            rw [FreeSemigroup.isSubword_iff, toList_mirrorWord2]; exact ⟨[0], [], rfl⟩⟩
        cases fz with
        | zero =>
          simp only [FlatWordSemiring.zero_eq, FlatWordSemiring.mul_word_word_of_mem hux huy hu2,
            FlatWordSemiring.mul_word_word_of_mem hu2 hux hsub, mul_zero, zero_mul, h_add_0]
        | word uz huz =>
          by_cases hz0 : uz = FreeSemigroup.of 0
          · subst hz0; rfl
          · have hpos := List.length_pos_iff_ne_nil.mpr uz.toList_ne_nil
            let w12 := FreeSemigroup.of 0 * FreeSemigroup.ofList [1, 1] (by simp)
            let w23 := FreeSemigroup.ofList [1, 1] (by simp) * FreeSemigroup.of 0
            have hw12l : w12.toList = [0, 1, 1] := by simp [w12]
            have hw23l : w23.toList = [1, 1, 0] := by simp [w23]
            have hlen12 : ([0, 1, 1] : List ℕ).length = 3 := rfl
            have hlen23 : ([1, 1, 0] : List ℕ).length = 3 := rfl
            have hno1 : w12 * uz ∉ wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) :=
              fun ⟨w, hw, hs⟩ ↦ by
                rw [Set.mem_singleton_iff] at hw; subst hw
                rw [FreeSemigroup.isSubword_iff, toList_mirrorWord2] at hs
                have hlen4 : 4 ≤ (w12 * uz).toList.length := by
                  rw [FreeSemigroup.toList_mul, hw12l, List.length_append, hlen12]; omega
                have heq := mirrorWord2_infix_four hs hlen4
                rw [FreeSemigroup.toList_mul, hw12l] at heq
                simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                exact hz0 (FreeSemigroup.toList_injective (by simp [heq]))
            have hno2 : uz * w23 ∉ wordSubwords ({mirrorWord 2} : Set (FreeSemigroup ℕ)) :=
              fun ⟨w, hw, hs⟩ ↦ by
                rw [Set.mem_singleton_iff] at hw; subst hw
                rw [FreeSemigroup.isSubword_iff, toList_mirrorWord2] at hs
                have hlen4 : 4 ≤ (uz * w23).toList.length := by
                  rw [FreeSemigroup.toList_mul, hw23l, List.length_append, hlen23]; omega
                have heq := mirrorWord2_infix_four hs hlen4
                rw [FreeSemigroup.toList_mul, hw23l] at heq
                have hl1 : uz.toList.length = 1 := by
                  have hlen := congrArg List.length heq
                  have h4 : ([0, 1, 1, 0] : List ℕ).length = 4 := rfl
                  rw [List.length_append, hlen23, h4] at hlen; omega
                obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hl1
                rw [hc] at heq; simp only [List.singleton_append, List.cons.injEq] at heq
                exact hz0 (FreeSemigroup.toList_injective (by rw [hc]; simp [heq.1]))
            rw [FlatWordSemiring.mul_word_word_of_mem hux huy hu2,
              FlatWordSemiring.mul_word_word_of_notMem hu2 huz hno1, mul_assoc,
              FlatWordSemiring.mul_word_word_of_mem huy hux h23,
              FlatWordSemiring.mul_word_word_of_notMem huz h23 hno2]

theorem exchange_rTerm {m : ℕ} (hm : 1 ≤ m) (v : ZVar m → HatMirrorWordSemiring 2) :
    (rTerm m hm).realize v + (tWord m hm).toTerm.realize v =
      (rTerm m hm).realize v + (tWord m hm).toTerm.realize v + (sWord m hm).toTerm.realize v ∧
    (rTerm m hm).realize v + (tWord m hm).toTerm.realize v + (sWord m hm).toTerm.realize v =
      (rTerm m hm).realize v + (sWord m hm).toTerm.realize v := by
  have hwr_mem : wRightAnchor m ∈ rSet m hm := Finset.mem_erase.mpr ⟨(by
    intro h; have hlast := congrArg (List.getLast? ∘ FreeSemigroup.toList) h
    simp [wRightAnchor, tWord, wEdge2] at hlast), by simp [qSet]⟩
  have hwr_le : natLE (v .a * v (.b (Fin.last m)) * v .a) ((rTerm m hm).realize v) := by
    have h1 := natLE_finsetSum (rSet_nonempty m hm) (FreeSemigroup.lift v) hwr_mem
    rw [realize_rTerm]; simpa [lift_wRightAnchor] using h1
  have ht : (tWord m hm).toTerm.realize v = v .a * v (.b (Fin.last m)) * v (.c ⟨m - 1, by omega⟩) :=
    by rw [FreeSemigroup.realize_toTerm, lift_tWord]
  have hs : (sWord m hm).toTerm.realize v = v (.c ⟨m - 1, by omega⟩) * v (.b (Fin.last m)) * v .a :=
    by rw [FreeSemigroup.realize_toTerm, lift_sWord]
  have hex := hatMirrorWord2_exchange (v .a) (v (.b (Fin.last m))) (v (.c ⟨m - 1, by omega⟩))
  have hs_le : natLE ((sWord m hm).toTerm.realize v)
      ((rTerm m hm).realize v + (tWord m hm).toTerm.realize v) := by
    rw [hs, ht]; refine natLE_trans ?_ (add_natLE_add hwr_le (natLE_refl _))
    rw [hex]; exact natLE_add_right _ _
  have ht_le : natLE ((tWord m hm).toTerm.realize v)
      ((rTerm m hm).realize v + (sWord m hm).toTerm.realize v) := by
    rw [hs, ht]; refine natLE_trans ?_ (add_natLE_add hwr_le (natLE_refl _))
    rw [← hex]; exact natLE_add_right _ _
  refine ⟨?_, ?_⟩
  · rw [eq_comm, add_comm ((rTerm m hm).realize v + _)]; exact natLE_iff.mp hs_le
  · rw [add_assoc, add_comm ((tWord m hm).toTerm.realize v), ← add_assoc,
      add_comm ((rTerm m hm).realize v + _)]; exact natLE_iff.mp ht_le

theorem satisfiesEquation_qTerm_add_sWord {m : ℕ} (hm : 1 ≤ m) :
    SatisfiesEquation (HatMirrorWordSemiring 2) (qTerm m)
      (addTerm (qTerm m) (sWord m hm).toTerm) := fun v ↦ by
  rw [realize_addTerm, realize_qTerm_eq_rTerm_add_tWord hm v]; exact (exchange_rTerm hm v).1

/-! #### Short and Long Absorption Characterizations (`ind:lem:short`, `ind:lem:long`) -/

private lemma list_flatMap_eq_abba {α : Type*} {f : α → List ℕ}
    (hf : ∀ z, f z = [0] ∨ f z = [1] ∨ f z = [1, 1] ∨ f z = [1, 0])
    {l : List α} (h : l.flatMap f = [0, 1, 1, 0]) :
    (∃ z₀ z₁ z₂ z₃, l = [z₀, z₁, z₂, z₃] ∧
      f z₀ = [0] ∧ f z₁ = [1] ∧ f z₂ = [1] ∧ f z₃ = [0]) ∨
    (∃ z₀ z₁ z₂, l = [z₀, z₁, z₂] ∧ f z₀ = [0] ∧
      ((f z₁ = [1, 1] ∧ f z₂ = [0]) ∨ (f z₁ = [1] ∧ f z₂ = [1, 0]))) := by
  have h1 : ∀ z, 1 ≤ (f z).length := fun z ↦ by rcases hf z with e | e | e | e <;> simp [e]
  rcases l with _ | ⟨z₀, _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, _ | ⟨z₄, l'⟩⟩⟩⟩⟩
  · simp at h
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    rcases hf z₀ with h0 | h0 | h0 | h0 <;> simp [h0] at h
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    rcases hf z₀ with h0 | h0 | h0 | h0 <;> rcases hf z₁ with h1' | h1' | h1' | h1' <;>
      simp [h0, h1'] at h
  · right; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    rcases hf z₀ with h0 | h0 | h0 | h0 <;> rcases hf z₁ with h1' | h1' | h1' | h1' <;>
      rcases hf z₂ with h2' | h2' | h2' | h2' <;> simp [h0, h1', h2'] at h
    exacts [⟨z₀, z₁, z₂, rfl, h0, Or.inr ⟨h1', h2'⟩⟩, ⟨z₀, z₁, z₂, rfl, h0, Or.inl ⟨h1', h2'⟩⟩]
  · left; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    rcases hf z₀ with h0 | h0 | h0 | h0 <;> rcases hf z₁ with h1' | h1' | h1' | h1' <;>
      rcases hf z₂ with h2' | h2' | h2' | h2' <;> rcases hf z₃ with h3' | h3' | h3' | h3' <;>
      simp [h0, h1', h2', h3'] at h
    exact ⟨z₀, z₁, z₂, z₃, rfl, h0, h1', h2', h3'⟩
  · exfalso; have hlen := congrArg List.length h
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at hlen
    have := h1 z₀; have := h1 z₁; have := h1 z₂; have := h1 z₃; have := h1 z₄; omega

private lemma thetaDelList_mem_set {m : ℕ} (x z : ZVar m) :
    thetaDelList x z = [0] ∨ thetaDelList x z = [1] ∨
      thetaDelList x z = [1, 1] ∨ thetaDelList x z = [1, 0] := by
  cases z <;> [exact Or.inl rfl; skip; skip] <;> dsimp [thetaDelList] <;> split_ifs <;> simp

private lemma thetaDelList_is_b {m : ℕ} {x z : ZVar m}
    (h : thetaDelList x z = [1] ∨ thetaDelList x z = [1, 1]) : ∃ i, z = .b i := by
  cases z with
  | a => simp at h | b i => exact ⟨i, rfl⟩
  | c _ => dsimp [thetaDelList] at h; split_ifs at h <;> simp at h

private lemma thetaDelList_eq_ba_or_a {m : ℕ} {x z : ZVar m}
    (h : thetaDelList x z = [0] ∨ thetaDelList x z = [1, 0]) : z = .a ∨ ∃ j, z = .c j := by
  cases z with
  | a => exact Or.inl rfl | c j => exact Or.inr ⟨j, rfl⟩
  | b _ => dsimp [thetaDelList] at h; split_ifs at h <;> simp at h

private lemma a_mem_of_qTerm_absorb {m : ℕ} (hm1 : 1 ≤ m) {w : FreeSemigroup (ZVar m)}
    (hsat : SatisfiesEquation (HatMirrorWordSemiring 2) (qTerm m) (addTerm (qTerm m) w.toTerm)) :
    ZVar.a ∈ w.vars := by
  by_contra hna
  let v₀ : ZVar m → HatMirrorWordSemiring 2 :=
    fun z ↦ if z = .a then ZeroAdjunction.zero else word2a
  have hq0 : (qTerm m).realize v₀ = ZeroAdjunction.zero := by
    rw [realize_qTerm]
    refine natLE_antisymm ((finsetSum_natLE_iff _ _).mpr fun u hu ↦ ?_)
      (zeroAdjunction_natLE_zero _)
    rw [(zeroAdjunction_lift_eq_zero_iff _ u).mpr
      ⟨.a, FreeSemigroup.mem_vars.mp (a_mem_vars_of_mem_sSet (hm := hm1)
        (Finset.mem_insert_of_mem hu)), by simp [v₀]⟩]
  have hw0 : w.toTerm.realize v₀ ≠ ZeroAdjunction.zero := by
    rw [FreeSemigroup.realize_toTerm, ne_eq, zeroAdjunction_lift_eq_zero_iff]
    rintro ⟨z, hz, hzv⟩
    have hza : z ≠ .a := fun h ↦ hna (FreeSemigroup.mem_vars.mpr (h ▸ hz))
    simp only [v₀, hza, ↓reduceIte] at hzv; exact hatWord2_ne_zero hzv
  have h0 := hsat v₀; rw [realize_addTerm, hq0, ZeroAdjunction.zero_add] at h0
  exact hw0 h0.symm

private lemma thetaDel_flatMap_eq_abba {m : ℕ} {w : FreeSemigroup (ZVar m)}
    (hsat : SatisfiesEquation (HatMirrorWordSemiring 2) (qTerm m) (addTerm (qTerm m) w.toTerm))
    (hm1 : 1 ≤ m) {x : ZVar m} (hxa : x ≠ .a) (hxw : x ∉ w.vars) :
    w.toList.flatMap (thetaDelList x) = [0, 1, 1, 0] := by
  have h1 := hsat (thetaDel x)
  rw [realize_addTerm, deletion_qTerm hm1 hxa, FreeSemigroup.realize_toTerm, add_comm] at h1
  have hle := hatMirrorWord_natLE_hatWord_iff.mp (natLE_iff.mpr h1.symm)
  rw [lift_thetaDel_eq_of_notMem hxw] at hle
  split_ifs at hle with hinf
  · rcases hle with hzero | hword
    · exact False.elim (hatWord2_ne_zero hzero)
    · have h' := congrArg FreeSemigroup.toList
        (FlatWordSemiring.word_inj.mp (zeroAdjunction_of_injective hword))
      simpa using h'
  · rcases hle with hzero | htop
    · cases hzero
    · exact False.elim (hatWord_ne_hatTop _ _ htop.symm)

private lemma short_four_eq_wLeftAnchor {m : ℕ} (hm : 2 ≤ m) {w : FreeSemigroup (ZVar m)}
    (hsat : SatisfiesEquation (HatMirrorWordSemiring 2) (qTerm m) (addTerm (qTerm m) w.toTerm))
    (ha_mem : ZVar.a ∈ w.vars) {z₀ z₁ z₂ z₃ : ZVar m} (hlist : w.toList = [z₀, z₁, z₂, z₃])
    (h0 : ∃ x₀, thetaDelList x₀ z₁ = [1] ∧ thetaDelList x₀ z₂ = [1] ∧
      thetaDelList x₀ z₀ = [0] ∧ thetaDelList x₀ z₃ = [0]) : w = wLeftAnchor m := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨_, g1, g2, g0, g3⟩ := h0
  obtain ⟨i, rfl⟩ := thetaDelList_is_b (Or.inl g1)
  obtain ⟨j, rfl⟩ := thetaDelList_is_b (Or.inl g2)
  have hfor : ∀ x : ZVar m, x ≠ .a → x ∉ ({z₀, .b i, .b j, z₃} : Finset (ZVar m)) →
      thetaDelList x z₀ = [0] ∧ thetaDelList x (.b i) = [1] ∧
        thetaDelList x (.b j) = [1] ∧ thetaDelList x z₃ = [0] := fun x hxa hxn ↦ by
    have hxw : x ∉ w.vars := by
      rw [FreeSemigroup.mem_vars, hlist]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hxn
    have hfx := thetaDel_flatMap_eq_abba hsat hm1 hxa hxw; rw [hlist] at hfx
    rcases list_flatMap_eq_abba (thetaDelList_mem_set x) hfx with
      ⟨_, _, _, _, hy, k0, k1, k2, k3⟩ | ⟨_, _, _, hy, _⟩
    · simp only [List.cons.injEq, and_true] at hy
      rcases hy with ⟨rfl, h1, h2, rfl⟩; subst h1 h2; exact ⟨k0, k1, k2, k3⟩
    · simp at hy
  have hz0_ac := thetaDelList_eq_ba_or_a (Or.inl g0)
  have hz3_ac := thetaDelList_eq_ba_or_a (Or.inl g3)
  let s4 : Finset (ZVar m) :=
    {.b ⟨0, by omega⟩, .c ⟨0, by omega⟩, .b ⟨1, by omega⟩, .c ⟨1, by omega⟩}
  have hs4_card : s4.card = 4 := by
    have hc01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h
    simp [s4, hc01]
  have ha_in : ZVar.a ∈ ({z₀, .b i, .b j, z₃} : Finset (ZVar m)) := by
    rw [FreeSemigroup.mem_vars, hlist] at ha_mem
    simpa [Finset.mem_insert, Finset.mem_singleton] using ha_mem
  have hlt : (({z₀, .b i, .b j, z₃} : Finset (ZVar m)).erase ZVar.a).card < s4.card := by
    have h1 := Finset.card_erase_lt_of_mem ha_in
    have h2 : ({z₀, .b i, .b j, z₃} : Finset (ZVar m)).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    omega
  obtain ⟨x, hxs4, hxne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hxa : x ≠ .a := fun h ↦ by subst h; simp [s4] at hxs4
  have hxn : x ∉ ({z₀, .b i, .b j, z₃} : Finset (ZVar m)) :=
    fun h ↦ hxne (Finset.mem_erase.mpr ⟨hxa, h⟩)
  have hxp : x.pathPos < 2 * m := by
    simp only [s4, Finset.mem_insert, Finset.mem_singleton] at hxs4
    rcases hxs4 with rfl | rfl | rfl | rfl <;> dsimp [ZVar.pathPos] <;> omega
  have hfx := hfor x hxa hxn
  have hnot_last : ∀ b : Fin (m + 1), thetaDelList x (.b b) = [1] → b ≠ Fin.last m :=
    fun b hb hbl ↦ by
      subst hbl; rw [thetaDelList_b_ge (by simp [Fin.val_last]; omega)] at hb; cases hb
  have hbm : ZVar.b (Fin.last m) ∉ ({z₀, .b i, .b j, z₃} : Finset (ZVar m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | h | h | rfl)
    · rcases hz0_ac with h | ⟨_, h⟩ <;> cases h
    · exact hnot_last i hfx.2.1 (ZVar.b.inj h).symm
    · exact hnot_last j hfx.2.2.1 (ZVar.b.inj h).symm
    · rcases hz3_ac with h | ⟨_, h⟩ <;> cases h
  have hfbm := hfor (.b (Fin.last m)) (by simp) hbm
  have h_is_a : ∀ z : ZVar m, (z = .a ∨ ∃ k : Fin m, z = .c k) →
      thetaDelList (.b (Fin.last m)) z = [0] → z = .a := fun z hzac hz ↦
    hzac.elim id fun ⟨k, hk⟩ ↦ by
      subst hk; rw [thetaDelList_c_lt (by simp [ZVar.pathPos, Fin.val_last]; omega)] at hz; cases hz
  have hz0_a : z₀ = .a := h_is_a z₀ hz0_ac hfbm.1
  have hz3_a : z₃ = .a := h_is_a z₃ hz3_ac hfbm.2.2.2
  subst hz0_a hz3_a
  have hfc := hfor (.c ⟨0, by omega⟩) (by simp) (by simp [Finset.mem_insert, Finset.mem_singleton])
  have h_is_b0 : ∀ b : Fin (m + 1), thetaDelList (.c ⟨0, by omega⟩) (.b b) = [1] → b = 0 :=
    fun b hb ↦ by
      by_contra hne; have hne' : b.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      rw [thetaDelList_b_ge (by dsimp [ZVar.pathPos]; omega)] at hb; cases hb
  obtain rfl : i = 0 := h_is_b0 i hfc.2.1
  obtain rfl : j = 0 := h_is_b0 j hfc.2.2.1
  exact FreeSemigroup.toList_injective (by simp [hlist, wLeftAnchor])

private lemma short_three_mem_sSet {m : ℕ} (hm : 2 ≤ m) {w : FreeSemigroup (ZVar m)}
    (hsat : SatisfiesEquation (HatMirrorWordSemiring 2) (qTerm m) (addTerm (qTerm m) w.toTerm))
    (ha_mem : ZVar.a ∈ w.vars) {z₀ z₁ z₂ : ZVar m} (hlist : w.toList = [z₀, z₁, z₂])
    (hx₀ : ∃ x₀, thetaDelList x₀ z₀ = [0] ∧
      ((thetaDelList x₀ z₁ = [1, 1] ∧ thetaDelList x₀ z₂ = [0]) ∨
       (thetaDelList x₀ z₁ = [1] ∧ thetaDelList x₀ z₂ = [1, 0]))) : w ∈ sSet m (by omega) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨_, g0, gbr⟩ := hx₀
  obtain ⟨i, rfl⟩ : ∃ i, z₁ = .b i :=
    thetaDelList_is_b (gbr.elim (fun h ↦ Or.inr h.1) (fun h ↦ Or.inl h.1))
  have hz₀_cases := thetaDelList_eq_ba_or_a (Or.inl g0)
  have hz₂_cases := thetaDelList_eq_ba_or_a (gbr.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2))
  have ha_cases : z₀ = .a ∨ z₂ = .a := by
    rw [FreeSemigroup.mem_vars, hlist] at ha_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem
    rcases ha_mem with rfl | h | h <;> first | exact Or.inl rfl | exact Or.inr h.symm | cases h
  have hdel : ∀ x : ZVar m, x ≠ .a → x ∉ ({z₀, .b i, z₂} : Finset (ZVar m)) →
      [z₀, .b i, z₂].flatMap (thetaDelList x) = [0, 1, 1, 0] := fun x hxa hxn ↦ by
    have hxw : x ∉ w.vars := by
      rw [FreeSemigroup.mem_vars, hlist]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hxn
    simpa [hlist] using thetaDel_flatMap_eq_abba hsat hm1 hxa hxw
  have force_last : (z₀ = .a ∧ z₂ = .a) ∨
      (∃ k : Fin m, z₀ = .c k ∧ z₂ = .a) → i = Fin.last m := fun hcase ↦ by
    by_contra hne
    have hbm : ZVar.b (Fin.last m) ∉ ({z₀, .b i, z₂} : Finset (ZVar m)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h)
      · rcases hcase with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases h
      · exact hne (ZVar.b.inj h).symm
      · rcases hcase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
    have hf := hdel (.b (Fin.last m)) (by simp) hbm
    have hlt : 2 * i.1 < (ZVar.b (Fin.last m)).pathPos := by
      rw [ZVar.pathPos, Fin.val_last]; have := Fin.val_lt_last hne; omega
    rcases hcase with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · simp [thetaDelList_b_lt hlt] at hf
    · have hck : 2 * k.1 + 1 < (ZVar.b (Fin.last m)).pathPos := by
        rw [ZVar.pathPos, Fin.val_last]; have := k.isLt; omega
      simp [thetaDelList_b_lt hlt, thetaDelList_c_lt hck] at hf
  rcases ha_cases with rfl | rfl
  · rcases hz₂_cases with rfl | ⟨j, rfl⟩
    · obtain rfl := force_last (Or.inl ⟨rfl, rfl⟩)
      have hw_eq : w = wRightAnchor m :=
        FreeSemigroup.toList_injective (by simp [hlist, wRightAnchor])
      rw [hw_eq, mem_sSet_iff, mem_qSet_iff]; exact Or.inr (Or.inr (Or.inl rfl))
    · by_cases hadj : i.1 = j.1 ∨ i.1 = j.1 + 1
      · rcases hadj with hij | hij
        · obtain rfl : i = j.castSucc := Fin.ext hij
          have hw_eq : w = wEdge1 m j := FreeSemigroup.toList_injective (by simp [hlist, wEdge1])
          rw [hw_eq, mem_sSet_iff, mem_qSet_iff]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))
        · obtain rfl : i = j.succ := Fin.ext hij
          have hw_eq : w = wEdge2 m j := FreeSemigroup.toList_injective (by simp [hlist, wEdge2])
          rw [hw_eq, mem_sSet_iff, mem_qSet_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))
      · exfalso; push Not at hadj
        obtain ⟨x, hxa, hxb, hxc, hbet⟩ := ZVar.exists_zVar_between hadj.1 hadj.2
        have hf := hdel x hxa (by simp [Finset.mem_insert, Finset.mem_singleton, hxa, hxb, hxc])
        rcases hbet with ⟨hb, hc⟩ | ⟨hc, hb⟩
        · have hb' : 2 * i.1 < x.pathPos := hb
          have hc' : x.pathPos ≤ 2 * j.1 + 1 := by rw [ZVar.pathPos] at hc; omega
          simp [thetaDelList_b_lt hb', thetaDelList_c_ge hc'] at hf
        · have hb' : x.pathPos ≤ 2 * i.1 := by rw [ZVar.pathPos] at hb; omega
          have hc' : 2 * j.1 + 1 < x.pathPos := hc
          simp [thetaDelList_b_ge hb', thetaDelList_c_lt hc'] at hf
  · rcases hz₀_cases with rfl | ⟨h, rfl⟩
    · obtain rfl := force_last (Or.inl ⟨rfl, rfl⟩)
      have hw_eq : w = wRightAnchor m :=
        FreeSemigroup.toList_injective (by simp [hlist, wRightAnchor])
      rw [hw_eq, mem_sSet_iff, mem_qSet_iff]; exact Or.inr (Or.inr (Or.inl rfl))
    · obtain rfl := force_last (Or.inr ⟨h, rfl, rfl⟩)
      have hlast : h = ⟨m - 1, by omega⟩ := by
        let cm1 : Fin m := ⟨m - 1, by omega⟩
        by_contra hne; have hne' : h.1 ≠ m - 1 := fun e ↦ hne (Fin.ext e)
        have hcn : ZVar.c cm1 ∉
            ({ZVar.c h, .b (Fin.last m), .a} : Finset (ZVar m)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (e | e | e)
          · exact hne' (congrArg Fin.val (ZVar.c.inj e)).symm
          · cases e
          · cases e
        have hf := hdel (.c cm1) (by simp) hcn
        have hch : 2 * h.1 + 1 < (ZVar.c cm1).pathPos := by
          change 2 * h.1 + 1 < 2 * (m - 1) + 1; have := h.isLt; omega
        have hbm : (ZVar.c cm1).pathPos ≤ 2 * (Fin.last m).1 := by
          change 2 * (m - 1) + 1 ≤ 2 * (Fin.last m).1; rw [Fin.val_last]; omega
        simp [thetaDelList_c_lt hch, thetaDelList_b_ge hbm, thetaDelList_a] at hf
      subst hlast
      rw [show w = sWord m hm1 from FreeSemigroup.toList_injective (by simp [hlist, sWord]),
        mem_sSet_iff]; exact Or.inl rfl

/-- **Lemma `ind:lem:short` (Short-word absorption)**: for `m ≥ 2` and `w ∈ Z_m^+` with
`w.length ≤ 4`, `Â_2 ⊨ Q_m ≈ Q_m + w` iff `w ∈ S_m`. -/
theorem short_absorb_qTerm_iff {m : ℕ} (hm : 2 ≤ m) {w : FreeSemigroup (ZVar m)}
    (hw : w.length ≤ 4) :
    SatisfiesEquation (HatMirrorWordSemiring 2) (qTerm m) (addTerm (qTerm m) w.toTerm) ↔
      w ∈ sSet m (by omega) := by
  have hm1 : 1 ≤ m := by omega
  constructor
  · intro hsat; have ha_mem := a_mem_of_qTerm_absorb hm1 hsat
    have hlt : (insert ZVar.a w.vars).card < Fintype.card (ZVar m) := by
      have h1 := Finset.card_insert_le ZVar.a w.vars
      have h2 : w.vars.card ≤ w.toList.length := by
        rw [FreeSemigroup.vars_def]; exact List.toFinset_card_le _
      rw [FreeSemigroup.length_toList] at h2; rw [ZVar.card_zVar]; omega
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hx₀a : x₀ ≠ .a := fun h ↦ hx₀ (h ▸ by simp)
    have hx₀w : x₀ ∉ w.vars := fun h ↦ hx₀ (Finset.mem_insert_of_mem h)
    rcases list_flatMap_eq_abba (thetaDelList_mem_set x₀)
        (thetaDel_flatMap_eq_abba hsat hm1 hx₀a hx₀w) with
      ⟨z₀, z₁, z₂, z₃, hlist, g0, g1, g2, g3⟩ | ⟨z₀, z₁, z₂, hlist, g0, gbr⟩
    · rw [short_four_eq_wLeftAnchor hm hsat ha_mem hlist ⟨x₀, g1, g2, g0, g3⟩,
        mem_sSet_iff, mem_qSet_iff]; exact Or.inr (Or.inl rfl)
    · exact short_three_mem_sSet hm hsat ha_mem hlist ⟨x₀, g0, gbr⟩
  · intro hwm; rw [mem_sSet_iff] at hwm; rcases hwm with hsw | hq
    · rw [hsw]; exact satisfiesEquation_qTerm_add_sWord hm1
    · intro v; rw [realize_addTerm, FreeSemigroup.realize_toTerm, realize_qTerm,
        eq_comm, add_comm, ← natLE_iff]
      exact natLE_finsetSum (qSet_nonempty m) (FreeSemigroup.lift v) hq

/-- **Lemma `ind:lem:long` (Long-word absorption)**: for `m ≥ 2` and `w ∈ Z_m^+` with
`w.length ≥ 5`, `Â_2 ⊨ Q_m ≈ Q_m + w` iff `c(w) = Z_m`. -/
theorem long_absorb_qTerm_iff {m : ℕ} (hm : 2 ≤ m) {w : FreeSemigroup (ZVar m)}
    (hw : 5 ≤ w.length) :
    SatisfiesEquation (HatMirrorWordSemiring 2) (qTerm m) (addTerm (qTerm m) w.toTerm) ↔
      w.vars = Finset.univ := by
  have hm1 : 1 ≤ m := by omega
  constructor
  · intro hsat; by_contra hne
    obtain ⟨x, hxw⟩ : ∃ x : ZVar m, x ∉ w.vars := by
      by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
    by_cases hxa : x = .a
    · exact hxw (hxa ▸ a_mem_of_qTerm_absorb hm1 hsat)
    · have h1 := hsat (thetaDel x)
      rw [realize_addTerm, deletion_qTerm hm1 hxa, FreeSemigroup.realize_toTerm] at h1
      let g : ZVar m → MirrorWordFlatSemiring 2 := fun z ↦
        flatWord2 (thetaDelList x z) (thetaDelList_ne_nil x z) (thetaDelList_infix x z)
      have hcon : FreeSemigroup.lift (thetaDel x) w =
          FreeSemigroup.lift (ZeroAdjunction.of ∘ g) w :=
        freeSemigroup_lift_congr fun z hz ↦ by
          have hzx : z ≠ x := fun h ↦ hxw (FreeSemigroup.mem_vars.mpr (h ▸ hz))
          simp [thetaDel_ne hzx, g, hatWord2]
      have hlen : 2 * 2 < w.toList.length := by rw [FreeSemigroup.length_toList]; omega
      rw [hcon, zeroAdjunction_lift_of_comp,
        lift_mirrorWordFlat_eq_zero_of_length_gt (by decide : 1 ≤ 2) g w hlen,
        add_hatTop_right] at h1
      exact hatWord2_ne_hatTop h1
  · intro huniv v; rw [realize_addTerm, FreeSemigroup.realize_toTerm]
    by_cases hzero : ∃ z : ZVar m, v z = ZeroAdjunction.zero
    · obtain ⟨z, hz⟩ := hzero
      have hzw : z ∈ w.toList := FreeSemigroup.mem_vars.mp (huniv ▸ Finset.mem_univ z)
      rw [(zeroAdjunction_lift_eq_zero_iff v w).mpr ⟨z, hzw, hz⟩, ZeroAdjunction.add_zero]
    · push Not at hzero
      have hof : ∀ z : ZVar m, ∃ x : MirrorWordFlatSemiring 2, v z = ZeroAdjunction.of x :=
        fun z ↦ match h : v z with | .zero => False.elim (hzero z h) | .of x => ⟨x, rfl⟩
      choose g hg using hof
      have hlen : 2 * 2 < w.toList.length := by rw [FreeSemigroup.length_toList]; omega
      rw [show v = ZeroAdjunction.of ∘ g from funext hg, zeroAdjunction_realize_of_comp,
        qTerm_realize_mirrorWordFlat_eq_zero (by decide : 2 ≤ 2) g, zeroAdjunction_lift_of_comp,
        lift_mirrorWordFlat_eq_zero_of_length_gt (by decide : 1 ≤ 2) g w hlen,
        ZeroAdjunction.of_add_of, add_self]

end SeparatingIdentities

end Papers.arxiv_2610_23478
