module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2608_11771.Defs

/-!
# Order-Preserving Relabeling and Standardization (`arXiv:2608.11771`)

Relabeling invariance of permutation statistics (`splitMin`, `ascbot`, `desbot`, `asc`, `des`,
`first?`, `last?`) and permutation classes (`IsAltWord`, `IsJacobiPerm`, `IsAndreIPerm`,
`IsAndreIIPerm`) under functions strictly monotone on `S : Finset ℕ`, together with explicit
order-preserving standardization equivalences between equal-cardinality finite subsets of `ℕ`.

## Main declarations

- `isPermOf_map_image`, `splitMin_map`, `ascbot_map`, `desbot_map`, `asc_map`, `des_map`,
  `first?_map`, `last?_map`, `isAltWord_map_iff`, `isJacobiPerm_map_iff`,
  `isAndreWith_map_iff`, `isAndreIPerm_map_iff`, `isAndreIIPerm_map_iff`.
- `orderTransfer`, `orderTransfer_mem`, `orderTransfer_strictMono`, `orderTransfer_image`,
  `orderTransfer_symm_apply`.
- `permOfEquivOfCardEq`, `jacobiPermsEquivOfCardEq`, `andreIPermsEquivOfCardEq`,
  `andreIIPermsEquivOfCardEq`, `card_jacobiPerms_eq_of_card_eq`,
  `card_andreIPerms_eq_of_card_eq`, `card_andreIIPerms_eq_of_card_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_11771

section MapRelabeling

private lemma strictMonoOn_inj {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) :
    ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b := fun a ha b hb hfab ↦ by
  rcases lt_trichotomy a b with h | rfl | h
  · exact absurd hfab (ne_of_lt (hf a ha b hb h))
  · rfl
  · exact absurd hfab.symm (ne_of_lt (hf b hb a ha h))

private lemma strictMonoOn_lt_iff {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    f a < f b ↔ a < b := by
  refine ⟨fun hlt ↦ ?_, hf a ha b hb⟩
  rcases lt_trichotomy a b with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (not_lt_of_gt (hf b hb a ha h))

/-- Mapping a list permutation of `S` by a map strictly monotone on `S` yields a list
permutation of `S.image f`. -/
theorem isPermOf_map_image {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) {w : List ℕ} (hw : IsPermOf S w) :
    IsPermOf (S.image f) (w.map f) := by
  refine ⟨hw.1.map_on fun a ha b hb hfab ↦
    strictMonoOn_inj hf a ((hw.mem_iff a).mp ha) b ((hw.mem_iff b).mp hb) hfab, ?_⟩
  ext y; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, hw.mem_iff]

/-- Mapping commutes with `splitMin` for duplicate-free words supported on `S`. -/
theorem splitMin_map {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) {w : List ℕ} (hw : w ≠ []) (hnd : w.Nodup)
    (hwS : ∀ x ∈ w, x ∈ S) :
    splitMin (w.map f) (by simp [hw]) =
      ((splitMin w hw).1.map f, f (splitMin w hw).2.1, (splitMin w hw).2.2.map f) := by
  have hmS : (splitMin w hw).2.1 ∈ S := hwS _ (splitMin_min_mem w hw)
  have happ : w.map f = (splitMin w hw).1.map f ++ [f (splitMin w hw).2.1] ++
      (splitMin w hw).2.2.map f := by
    rw [← List.map_singleton, ← List.map_append, ← List.map_append, splitMin_append w hw]
  have hndf : (w.map f).Nodup := hnd.map_on fun a ha b hb ↦
    strictMonoOn_inj hf a (hwS a ha) b (hwS b hb)
  refine (splitMin_eq_iff (by simp [hw]) hndf).mpr ⟨happ, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    refine hf _ hmS _ (hwS a₀ ?_) (splitMin_lt_left hw ha₀)
    rw [← splitMin_append w hw]; simp [ha₀]
  · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    refine hf _ hmS _ (hwS b₀ ?_) (splitMin_lt_right hw hnd hb₀)
    rw [← splitMin_append w hw]; simp [hb₀]

/-- `first?` commutes with `List.map f`. -/
theorem first?_map (f : ℕ → ℕ) (w : List ℕ) : first? (w.map f) = (first? w).map f := by
  cases w <;> rfl

/-- `last?` commutes with `List.map f`. -/
theorem last?_map (f : ℕ → ℕ) (w : List ℕ) : last? (w.map f) = (last? w).map f := by
  simp [last?_def, List.getLast?_map]

/-- `ascbot` transforms by `Finset.image f` under maps strictly monotone on `S`. -/
theorem ascbot_map {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) {w : List ℕ} (hwS : ∀ x ∈ w, x ∈ S) :
    ascbot (w.map f) = (ascbot w).image f := by
  ext y
  simp only [mem_ascbot_iff, Finset.mem_image, List.length_map]
  constructor
  · rintro ⟨i, hi, hy, hlt⟩
    simp only [List.getElem_map] at hy hlt
    have hi1 : w[i] ∈ S := hwS _ (List.getElem_mem (by omega))
    have hi2 : w[i + 1] ∈ S := hwS _ (List.getElem_mem hi)
    exact ⟨w[i], ⟨i, hi, rfl, (strictMonoOn_lt_iff hf hi1 hi2).mp hlt⟩, hy⟩
  · rintro ⟨x, ⟨i, hi, hix, hlt⟩, hxy⟩
    have hi1 : w[i] ∈ S := hwS _ (List.getElem_mem (by omega))
    have hi2 : w[i + 1] ∈ S := hwS _ (List.getElem_mem hi)
    refine ⟨i, hi, ?_, ?_⟩
    · simp only [List.getElem_map]; exact (congrArg f hix).trans hxy
    · simp only [List.getElem_map]; exact (strictMonoOn_lt_iff hf hi1 hi2).mpr hlt

/-- `desbot` transforms by `Finset.image f` under maps strictly monotone on `S`. -/
theorem desbot_map {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) {w : List ℕ} (hwS : ∀ x ∈ w, x ∈ S) :
    desbot (w.map f) = (desbot w).image f := by
  ext y
  simp only [mem_desbot_iff, Finset.mem_image, List.length_map]
  constructor
  · rintro ⟨i, hi, hy, hlt⟩
    simp only [List.getElem_map] at hy hlt
    have hi1 : w[i + 1] ∈ S := hwS _ (List.getElem_mem hi)
    have hi2 : w[i] ∈ S := hwS _ (List.getElem_mem (by omega))
    exact ⟨w[i + 1], ⟨i, hi, rfl, (strictMonoOn_lt_iff hf hi1 hi2).mp hlt⟩, hy⟩
  · rintro ⟨x, ⟨i, hi, hix, hlt⟩, hxy⟩
    have hi1 : w[i + 1] ∈ S := hwS _ (List.getElem_mem hi)
    have hi2 : w[i] ∈ S := hwS _ (List.getElem_mem (by omega))
    refine ⟨i, hi, ?_, ?_⟩
    · simp only [List.getElem_map]; exact (congrArg f hix).trans hxy
    · simp only [List.getElem_map]; exact (strictMonoOn_lt_iff hf hi1 hi2).mpr hlt

/-- `asc` is invariant under strictly monotone relabeling on `S`. -/
theorem asc_map {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) {w : List ℕ} (hwS : ∀ x ∈ w, x ∈ S) :
    asc (w.map f) = asc w := by
  rw [asc_def, asc_def, ascbot_map hf hwS]
  refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
  obtain ⟨i, hi, hix, _⟩ := (mem_ascbot_iff w x).mp hx
  obtain ⟨j, hj, hjy, _⟩ := (mem_ascbot_iff w y).mp hy
  exact strictMonoOn_inj hf x (hix ▸ hwS _ (List.getElem_mem (by omega)))
    y (hjy ▸ hwS _ (List.getElem_mem (by omega))) hxy

/-- `des` is invariant under strictly monotone relabeling on `S`. -/
theorem des_map {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) {w : List ℕ} (hwS : ∀ x ∈ w, x ∈ S) :
    des (w.map f) = des w := by
  rw [des_def, des_def, desbot_map hf hwS]
  refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
  obtain ⟨i, hi, hix, _⟩ := (mem_desbot_iff w x).mp hx
  obtain ⟨j, hj, hjy, _⟩ := (mem_desbot_iff w y).mp hy
  exact strictMonoOn_inj hf x (hix ▸ hwS _ (List.getElem_mem (by omega)))
    y (hjy ▸ hwS _ (List.getElem_mem (by omega))) hxy

/-- `IsAltWord` is invariant under strictly monotone relabeling on `S`. -/
theorem isAltWord_map_iff {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) {w : List ℕ} (hwS : ∀ x ∈ w, x ∈ S) :
    IsAltWord (w.map f) ↔ IsAltWord w := by
  simp only [isAltWord_def, List.length_map]
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  have hj1 : w[j] ∈ S := hwS _ (List.getElem_mem (by omega))
  have hj2 : w[j + 1] ∈ S := hwS _ (List.getElem_mem hj)
  simp only [List.getElem_map]
  by_cases hev : Even j
  · simp [hev, strictMonoOn_lt_iff hf hj1 hj2]
  · simp [hev, strictMonoOn_lt_iff hf hj2 hj1]

/-- `IsJacobiPerm` is invariant under strictly monotone relabeling on `S`. -/
theorem isJacobiPerm_map_iff {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) :
    ∀ {w : List ℕ}, (∀ x ∈ w, x ∈ S) → (IsJacobiPerm (w.map f) ↔ IsJacobiPerm w) := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    intro hwS
    subst hn
    by_cases hw : w = []
    · subst hw; simp
    · have hwf : w.map f ≠ [] := by simp [hw]
      rw [isJacobiPerm_ne_nil_iff hwf, isJacobiPerm_ne_nil_iff hw]
      by_cases hnd : w.Nodup
      · have hndf : (w.map f).Nodup :=
          hnd.map_on fun a ha b hb ↦ strictMonoOn_inj hf a (hwS a ha) b (hwS b hb)
        have hsm := splitMin_map hf hw hnd hwS
        have hα : ∀ x ∈ (splitMin w hw).1, x ∈ S := fun x hx ↦
          hwS x (by rw [← splitMin_append w hw]; simp [hx])
        have hβ : ∀ x ∈ (splitMin w hw).2.2, x ∈ S := fun x hx ↦
          hwS x (by rw [← splitMin_append w hw]; simp [hx])
        rw [hsm]; dsimp only
        rw [ih _ (splitMin_length_left_lt w hw) rfl hα,
          ih _ (splitMin_length_right_lt w hw) rfl hβ]
        simp [hnd, hndf]
      · have hndf : ¬ (w.map f).Nodup := fun h ↦ hnd (h.of_map f)
        simp [hnd, hndf]

/-- `IsAndreWith` is invariant under strictly monotone relabeling respecting the relation. -/
theorem isAndreWith_map_iff {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) (rel₁ rel₂ : ℕ → ℕ → Prop)
    (hrel : ∀ a ∈ S, ∀ b ∈ S, rel₂ (f a) (f b) ↔ rel₁ a b) :
    ∀ {w : List ℕ}, w.Nodup → (∀ x ∈ w, x ∈ S) →
      (IsAndreWith rel₂ (w.map f) ↔ IsAndreWith rel₁ w) := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    intro hnd hwS
    subst hn
    by_cases hlen : w.length ≤ 1
    · simp [isAndreWith_of_length_le_one, hlen]
    · have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlenf : 2 ≤ (w.map f).length := by simp; omega
      rw [isAndreWith_iff_of_two_le rel₂ hlenf, isAndreWith_iff_of_two_le rel₁ (by omega)]
      dsimp only
      rw [splitMin_map hf hw hnd hwS]
      dsimp only
      have hα : ∀ x ∈ (splitMin w hw).1, x ∈ S := fun x hx ↦
        hwS x (by rw [← splitMin_append w hw]; simp [hx])
      have hβ : ∀ x ∈ (splitMin w hw).2.2, x ∈ S := fun x hx ↦
        hwS x (by rw [← splitMin_append w hw]; simp [hx])
      rw [ih _ (splitMin_length_left_lt w hw) rfl (splitMin_nodup_left hw hnd) hα,
        ih _ (splitMin_length_right_lt w hw) rfl (splitMin_nodup_right hw hnd) hβ]
      simp only [ne_eq, List.map_eq_nil_iff, List.mem_map]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
      constructor
      · intro h a ha
        obtain ⟨b', ⟨b, hb, rfl⟩, hrel'⟩ := h (f a) ⟨a, ha, rfl⟩
        exact ⟨b, hb, (hrel a (hα a ha) b (hβ b hb)).mp hrel'⟩
      · rintro h _ ⟨a, ha, rfl⟩
        obtain ⟨b, hb, hrel'⟩ := h a ha
        exact ⟨f b, ⟨b, hb, rfl⟩, (hrel a (hα a ha) b (hβ b hb)).mpr hrel'⟩

/-- `IsAndreIPerm` is invariant under strictly monotone relabeling on `S`. -/
theorem isAndreIPerm_map_iff {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) {w : List ℕ} (hnd : w.Nodup)
    (hwS : ∀ x ∈ w, x ∈ S) : IsAndreIPerm (w.map f) ↔ IsAndreIPerm w :=
  isAndreWith_map_iff hf (· < ·) (· < ·)
    (fun _ ha _ hb ↦ strictMonoOn_lt_iff hf ha hb) hnd hwS

/-- `IsAndreIIPerm` is invariant under strictly monotone relabeling on `S`. -/
theorem isAndreIIPerm_map_iff {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) {w : List ℕ} (hnd : w.Nodup)
    (hwS : ∀ x ∈ w, x ∈ S) : IsAndreIIPerm (w.map f) ↔ IsAndreIIPerm w :=
  isAndreWith_map_iff hf (fun a b ↦ b < a) (fun a b ↦ b < a)
    (fun _ ha _ hb ↦ strictMonoOn_lt_iff hf hb ha) hnd hwS

end MapRelabeling

section OrderTransfer

/-- Order-preserving transfer map from `S : Finset ℕ` to `T : Finset ℕ` when `S.card = T.card`,
sending each `x ∈ S` to the element of `T` of the same relative rank (`0` outside `S`). -/
def orderTransfer (S T : Finset ℕ) (hcard : S.card = T.card) (x : ℕ) : ℕ :=
  if hx : x ∈ S then
    (T.orderIsoOfFin rfl (Fin.cast hcard ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩)) : ℕ)
  else 0

theorem orderTransfer_mem {S T : Finset ℕ} (hcard : S.card = T.card) {x : ℕ} (hx : x ∈ S) :
    orderTransfer S T hcard x ∈ T := by
  simp only [orderTransfer, hx, ↓reduceDIte]
  exact (T.orderIsoOfFin rfl (Fin.cast hcard ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩))).2

theorem orderTransfer_strictMono {S T : Finset ℕ} (hcard : S.card = T.card) :
    ∀ a ∈ S, ∀ b ∈ S, a < b → orderTransfer S T hcard a < orderTransfer S T hcard b := by
  intro a ha b hb hab
  simp only [orderTransfer, ha, hb, ↓reduceDIte]
  exact (T.orderIsoOfFin rfl).lt_iff_lt.mpr
    ((Fin.castOrderIso hcard).lt_iff_lt.mpr ((S.orderIsoOfFin rfl).symm.lt_iff_lt.mpr hab))

theorem orderTransfer_symm_apply {S T : Finset ℕ} (hcard : S.card = T.card) {x : ℕ} (hx : x ∈ S) :
    orderTransfer T S hcard.symm (orderTransfer S T hcard x) = x := by
  have hmem := orderTransfer_mem hcard hx
  simp only [orderTransfer, hx, ↓reduceDIte] at hmem ⊢
  simp only [hmem, ↓reduceDIte]
  have hsub : (⟨(T.orderIsoOfFin rfl (Fin.cast hcard
      ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩)) : ℕ), hmem⟩ : ↥T) =
      T.orderIsoOfFin rfl (Fin.cast hcard ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩)) :=
    Subtype.eta _ _
  rw [hsub, OrderIso.symm_apply_apply]
  simp

theorem orderTransfer_image {S T : Finset ℕ} (hcard : S.card = T.card) :
    S.image (orderTransfer S T hcard) = T := by
  ext y; simp only [Finset.mem_image]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ orderTransfer_mem hcard hx, fun hy ↦ ?_⟩
  refine ⟨orderTransfer T S hcard.symm y, orderTransfer_mem hcard.symm hy,
    orderTransfer_symm_apply hcard.symm hy⟩

/-- Order-preserving bijection `PermOf S ≃ PermOf T` when `S.card = T.card`. -/
def permOfEquivOfCardEq {S T : Finset ℕ} (hcard : S.card = T.card) :
    PermOf S ≃ PermOf T where
  toFun := fun w ↦ ⟨w.1.map (orderTransfer S T hcard), by
    simpa only [orderTransfer_image hcard] using
      isPermOf_map_image (orderTransfer_strictMono hcard) w.2⟩
  invFun := fun w ↦ ⟨w.1.map (orderTransfer T S hcard.symm), by
    simpa only [orderTransfer_image hcard.symm] using
      isPermOf_map_image (orderTransfer_strictMono hcard.symm) w.2⟩
  left_inv := fun w ↦ Subtype.ext <| by
    dsimp only; rw [List.map_map]
    refine (List.map_congr_left fun x hx ↦ ?_).trans (List.map_id _)
    exact orderTransfer_symm_apply hcard ((w.2.mem_iff x).mp hx)
  right_inv := fun w ↦ Subtype.ext <| by
    dsimp only; rw [List.map_map]
    refine (List.map_congr_left fun y hy ↦ ?_).trans (List.map_id _)
    exact orderTransfer_symm_apply hcard.symm ((w.2.mem_iff y).mp hy)

/-- Order-preserving bijection between Jacobi permutations of `S` and `T`
when `S.card = T.card`. -/
def jacobiPermsEquivOfCardEq {S T : Finset ℕ} (hcard : S.card = T.card) :
    { w : List ℕ // w ∈ jacobiPerms S } ≃ { w : List ℕ // w ∈ jacobiPerms T } where
  toFun := fun w ↦
    let h := mem_jacobiPerms_iff.mp w.2
    ⟨((permOfEquivOfCardEq hcard) ⟨w.1, h.1⟩).1, mem_jacobiPerms_iff.mpr
      ⟨((permOfEquivOfCardEq hcard) ⟨w.1, h.1⟩).2,
        (isJacobiPerm_map_iff (orderTransfer_strictMono hcard)
          (fun x hx ↦ (h.1.mem_iff x).mp hx)).mpr h.2⟩⟩
  invFun := fun w ↦
    let h := mem_jacobiPerms_iff.mp w.2
    ⟨((permOfEquivOfCardEq hcard).symm ⟨w.1, h.1⟩).1, mem_jacobiPerms_iff.mpr
      ⟨((permOfEquivOfCardEq hcard).symm ⟨w.1, h.1⟩).2,
        (isJacobiPerm_map_iff (orderTransfer_strictMono hcard.symm)
          (fun y hy ↦ (h.1.mem_iff y).mp hy)).mpr h.2⟩⟩
  left_inv := fun w ↦ Subtype.ext <| by
    simpa only using congrArg Subtype.val
      ((permOfEquivOfCardEq hcard).symm_apply_apply ⟨w.1, (mem_jacobiPerms_iff.mp w.2).1⟩)
  right_inv := fun w ↦ Subtype.ext <| by
    simpa only using congrArg Subtype.val
      ((permOfEquivOfCardEq hcard).apply_symm_apply ⟨w.1, (mem_jacobiPerms_iff.mp w.2).1⟩)

/-- Order-preserving bijection between André I permutations of `S` and `T`
when `S.card = T.card`. -/
def andreIPermsEquivOfCardEq {S T : Finset ℕ} (hcard : S.card = T.card) :
    { w : List ℕ // w ∈ andreIPerms S } ≃ { w : List ℕ // w ∈ andreIPerms T } where
  toFun := fun w ↦
    let h := mem_andreIPerms_iff.mp w.2
    ⟨((permOfEquivOfCardEq hcard) ⟨w.1, h.1⟩).1, mem_andreIPerms_iff.mpr
      ⟨((permOfEquivOfCardEq hcard) ⟨w.1, h.1⟩).2,
        (isAndreIPerm_map_iff (orderTransfer_strictMono hcard) h.1.1
          (fun x hx ↦ (h.1.mem_iff x).mp hx)).mpr h.2⟩⟩
  invFun := fun w ↦
    let h := mem_andreIPerms_iff.mp w.2
    ⟨((permOfEquivOfCardEq hcard).symm ⟨w.1, h.1⟩).1, mem_andreIPerms_iff.mpr
      ⟨((permOfEquivOfCardEq hcard).symm ⟨w.1, h.1⟩).2,
        (isAndreIPerm_map_iff (orderTransfer_strictMono hcard.symm) h.1.1
          (fun y hy ↦ (h.1.mem_iff y).mp hy)).mpr h.2⟩⟩
  left_inv := fun w ↦ Subtype.ext <| by
    simpa only using congrArg Subtype.val
      ((permOfEquivOfCardEq hcard).symm_apply_apply ⟨w.1, (mem_andreIPerms_iff.mp w.2).1⟩)
  right_inv := fun w ↦ Subtype.ext <| by
    simpa only using congrArg Subtype.val
      ((permOfEquivOfCardEq hcard).apply_symm_apply ⟨w.1, (mem_andreIPerms_iff.mp w.2).1⟩)

/-- Order-preserving bijection between André II permutations of `S` and `T`
when `S.card = T.card`. -/
def andreIIPermsEquivOfCardEq {S T : Finset ℕ} (hcard : S.card = T.card) :
    { w : List ℕ // w ∈ andreIIPerms S } ≃ { w : List ℕ // w ∈ andreIIPerms T } where
  toFun := fun w ↦
    let h := mem_andreIIPerms_iff.mp w.2
    ⟨((permOfEquivOfCardEq hcard) ⟨w.1, h.1⟩).1, mem_andreIIPerms_iff.mpr
      ⟨((permOfEquivOfCardEq hcard) ⟨w.1, h.1⟩).2,
        (isAndreIIPerm_map_iff (orderTransfer_strictMono hcard) h.1.1
          (fun x hx ↦ (h.1.mem_iff x).mp hx)).mpr h.2⟩⟩
  invFun := fun w ↦
    let h := mem_andreIIPerms_iff.mp w.2
    ⟨((permOfEquivOfCardEq hcard).symm ⟨w.1, h.1⟩).1, mem_andreIIPerms_iff.mpr
      ⟨((permOfEquivOfCardEq hcard).symm ⟨w.1, h.1⟩).2,
        (isAndreIIPerm_map_iff (orderTransfer_strictMono hcard.symm) h.1.1
          (fun y hy ↦ (h.1.mem_iff y).mp hy)).mpr h.2⟩⟩
  left_inv := fun w ↦ Subtype.ext <| by
    simpa only using congrArg Subtype.val
      ((permOfEquivOfCardEq hcard).symm_apply_apply ⟨w.1, (mem_andreIIPerms_iff.mp w.2).1⟩)
  right_inv := fun w ↦ Subtype.ext <| by
    simpa only using congrArg Subtype.val
      ((permOfEquivOfCardEq hcard).apply_symm_apply ⟨w.1, (mem_andreIIPerms_iff.mp w.2).1⟩)

theorem card_jacobiPerms_eq_of_card_eq {S T : Finset ℕ} (hcard : S.card = T.card) :
    (jacobiPerms S).card = (jacobiPerms T).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (jacobiPermsEquivOfCardEq hcard), Fintype.card_coe]

theorem card_andreIPerms_eq_of_card_eq {S T : Finset ℕ} (hcard : S.card = T.card) :
    (andreIPerms S).card = (andreIPerms T).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (andreIPermsEquivOfCardEq hcard), Fintype.card_coe]

theorem card_andreIIPerms_eq_of_card_eq {S T : Finset ℕ} (hcard : S.card = T.card) :
    (andreIIPerms S).card = (andreIIPerms T).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (andreIIPermsEquivOfCardEq hcard), Fintype.card_coe]

end OrderTransfer

end Papers.arxiv_2608_11771
