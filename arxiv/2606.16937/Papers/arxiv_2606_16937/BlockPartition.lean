module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayelet Amsalem, Adi Jarden, Michał
   Pawlikowski, Piotr Szewczak, Boaz Tsaban, Lyubomyr Zdomskyy, "Combinatorial covering
   properties in an uncountable setting: canonical examples", arXiv:2606.16937 (v1),
   https://arxiv.org/abs/2606.16937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.SetTheory.Descriptive.GeneralizedBaire.Invariants

/-!
# Club Closures, Big-Interval Partitions, Iterated Jumps, and Block Quotients

Combinatorial partition and enumeration machinery on `κ.ord.ToType` for regular cardinals
`κ : Cardinal.{u}` under standard Lean axioms, developing the block-partition preliminaries for
the $\kappa$-Hurewicz Problem in `arXiv:2606.16937v1`:

1. **Normal bounds and club closures**: normal functions bounding arbitrary functions on
   `succOrdSet κ` (`exists_isNormal_le_on_succOrdSet`), characterizations of `Order.dirSupClosure`
   on `κ.ord.ToType` (`mem_dirSupClosure_ord_iff`,
   `mem_dirSupClosure_iff_mem_or_nonempty_isLUB`), equivalence between club sets and normal
   enumerations (`isClub_iff_isNormal_enumLarge`), and normality of the increasing enumeration of
   `Order.dirSupClosure x` for `x ∈ largeSubsets κ` (`isNormal_enumLarge_dirSupClosure`).
2. **Big-interval partitions**: for `Y ⊆ largeSubsets κ` with `#Y < kappaDominatingNumber κ`,
   existence of a strictly increasing `b : κ.ord.ToType → κ.ord.ToType` such that every `y ∈ Y`
   meets `κ`-many half-open intervals `[b α, b (Order.succ α))` in at least `5` points
   (`exists_strictMono_card_inter_Ico_ge_five`) and `κ`-many open intervals
   `(b α, b (Order.succ α))` in at least `4` points
   (`exists_strictMono_card_inter_Ioo_ge_four`).
3. **Iterated jumps and block quotients**: transfinite jump function `iterJump` ($\tilde{y}$)
   with base, successor, limit, strict monotonicity, and growth laws, together with the block
   quotient `blockQuot` ($x / a$) and its membership in `largeSubsets κ` for normal `a`.
4. **Relationship between `a` and `Order.dirSupClosure a`**: exact successor agreement of
   enumerations (`enumLarge_succ_eq_of_eq_dirSupClosure`) and membership of successor-indexed
   values of the closure enumeration in `a` (`enumLarge_dirSupClosure_succ_mem`).

## Main declarations

- `Papers.arxiv_2606_16937.exists_isNormal_le_on_succOrdSet`,
  `Papers.arxiv_2606_16937.mem_dirSupClosure_ord_iff`,
  `Papers.arxiv_2606_16937.mem_dirSupClosure_iff_mem_or_nonempty_isLUB`,
  `Papers.arxiv_2606_16937.isClub_iff_isNormal_enumLarge`,
  `Papers.arxiv_2606_16937.isClub_dirSupClosure_of_mem_largeSubsets`,
  `Papers.arxiv_2606_16937.dirSupClosure_mem_largeSubsets`,
  `Papers.arxiv_2606_16937.isNormal_enumLarge_dirSupClosure`
- `Papers.arxiv_2606_16937.exists_strictMono_card_inter_Ico_ge_five`,
  `Papers.arxiv_2606_16937.exists_strictMono_card_inter_Ioo_ge_four`
- `Papers.arxiv_2606_16937.iterJump`, `Papers.arxiv_2606_16937.iterJump_bot`,
  `Papers.arxiv_2606_16937.iterJump_succ`, `Papers.arxiv_2606_16937.iterJump_limit`,
  `Papers.arxiv_2606_16937.strictMono_iterJump`, `Papers.arxiv_2606_16937.le_iterJump`,
  `Papers.arxiv_2606_16937.lt_iterJump`
- `Papers.arxiv_2606_16937.blockQuot`, `Papers.arxiv_2606_16937.blockQuot_def`,
  `Papers.arxiv_2606_16937.mem_blockQuot_iff`,
  `Papers.arxiv_2606_16937.blockQuot_mem_largeSubsets`
- `Papers.arxiv_2606_16937.enumLarge_succ_eq_of_eq_dirSupClosure`,
  `Papers.arxiv_2606_16937.enumLarge_dirSupClosure_succ_mem`

## Source correspondence

- `HBS_v1.tex` (`arXiv:2606.16937v1`, Section 4):
  - Lemma 4.5: `Papers.arxiv_2606_16937.exists_isNormal_le_on_succOrdSet`.
  - Definition of $\overline{x}$ (L612–617):
    `Papers.arxiv_2606_16937.mem_dirSupClosure_ord_iff`,
    `Papers.arxiv_2606_16937.mem_dirSupClosure_iff_mem_or_nonempty_isLUB`.
  - Lemma 4.7 and Remark 4.8 (L619–626):
    `Papers.arxiv_2606_16937.isClub_iff_isNormal_enumLarge`,
    `Papers.arxiv_2606_16937.isClub_dirSupClosure_of_mem_largeSubsets`,
    `Papers.arxiv_2606_16937.dirSupClosure_mem_largeSubsets`,
    `Papers.arxiv_2606_16937.isNormal_enumLarge_dirSupClosure`.
  - Lemma 4.9:
    `Papers.arxiv_2606_16937.exists_strictMono_card_inter_Ico_ge_five`.
  - Corollary 4.10:
    `Papers.arxiv_2606_16937.exists_strictMono_card_inter_Ioo_ge_four`.
  - Iterated jump $\tilde{y}$ and block quotient $x / a$ (L713–733):
    `Papers.arxiv_2606_16937.iterJump`, `Papers.arxiv_2606_16937.iterJump_bot`,
    `Papers.arxiv_2606_16937.iterJump_succ`, `Papers.arxiv_2606_16937.iterJump_limit`,
    `Papers.arxiv_2606_16937.strictMono_iterJump`, `Papers.arxiv_2606_16937.le_iterJump`,
    `Papers.arxiv_2606_16937.lt_iterJump`, `Papers.arxiv_2606_16937.blockQuot`,
    `Papers.arxiv_2606_16937.blockQuot_def`, `Papers.arxiv_2606_16937.mem_blockQuot_iff`,
    `Papers.arxiv_2606_16937.blockQuot_mem_largeSubsets`.
  - Lemma 4.11:
    `Papers.arxiv_2606_16937.enumLarge_succ_eq_of_eq_dirSupClosure`,
    `Papers.arxiv_2606_16937.enumLarge_dirSupClosure_succ_mem`.
-/

public section

namespace Papers.arxiv_2606_16937

open Cardinal Function Order Ordinal Set
open scoped Cardinal Ordinal

universe u

variable {κ : Cardinal.{u}}

/-! ### 1. Normal bounds, directed supremum closure, and normal enumerations -/

section ClubClosure

/-- Every function `f : κ.ord.ToType → κ.ord.ToType` on a regular cardinal `κ` is bounded above
on successor elements `succOrdSet κ` by a normal function `g`. -/
theorem exists_isNormal_le_on_succOrdSet (hκ : κ.IsRegular)
    (f : κ.ord.ToType → κ.ord.ToType) :
    ∃ g : κ.ord.ToType → κ.ord.ToType, Order.IsNormal g ∧ ∀ α ∈ succOrdSet κ, f α ≤ g α :=
  Cardinal.exists_isNormal_le_on_succ hκ f

/-- Characterization of `Order.dirSupClosure x` on `κ.ord.ToType`: an element belongs to the
directed supremum closure of `x` iff it belongs to `x` or is a limit element that is the least
upper bound of `x ∩ Set.Iio α`. -/
theorem mem_dirSupClosure_ord_iff {x : Set κ.ord.ToType} {α : κ.ord.ToType} :
    α ∈ Order.dirSupClosure x ↔
      α ∈ x ∨ (Order.IsSuccLimit α ∧ IsLUB (x ∩ Set.Iio α) α) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hαx : α ∈ x
    · exact Or.inl hαx
    · obtain ⟨s, hsx, ⟨y₀, hy₀⟩, hslub⟩ := Order.mem_dirSupClosure_iff.mp h
      have hs_sub : s ⊆ x ∩ Set.Iio α := fun y hys ↦
        ⟨hsx hys, lt_of_le_of_ne (hslub.1 hys) fun heq ↦ hαx (heq ▸ hsx hys)⟩
      refine Or.inr ⟨⟨fun hmin ↦ (hs_sub hy₀).2.not_ge (hmin (hs_sub hy₀).2.le), fun β hβα ↦ ?_⟩,
        ⟨fun _ hy ↦ hy.2.le, fun u hu ↦ hslub.2 fun y hys ↦ hu (hs_sub hys)⟩⟩
      obtain ⟨y, hys, hβy, _⟩ := hslub.exists_between hβα.lt
      exact hβα.2 hβy (hs_sub hys).2
  · rcases h with hαx | ⟨hlim, hlub⟩
    · exact Order.subset_dirSupClosure x hαx
    · refine Order.mem_dirSupClosure_iff.mpr ⟨x ∩ Set.Iio α, Set.inter_subset_left, ?_, hlub⟩
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨β, hβα⟩ := not_isMin_iff.mp hlim.not_isMin
      exact hβα.not_ge (hlub.2 fun y hy ↦ by rw [hemp] at hy; exact False.elim hy)

/-- Equivalent supremum characterization of `Order.dirSupClosure x` on `κ.ord.ToType`: `α`
belongs to `Order.dirSupClosure x` iff `α ∈ x` or `x ∩ Set.Iio α` is nonempty with least upper
bound `α`. -/
theorem mem_dirSupClosure_iff_mem_or_nonempty_isLUB {x : Set κ.ord.ToType} {α : κ.ord.ToType} :
    α ∈ Order.dirSupClosure x ↔
      α ∈ x ∨ ((x ∩ Set.Iio α).Nonempty ∧ IsLUB (x ∩ Set.Iio α) α) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_dirSupClosure_ord_iff.mp h with hαx | ⟨hlim, hlub⟩
    · exact Or.inl hαx
    · refine Or.inr ⟨?_, hlub⟩
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨β, hβα⟩ := not_isMin_iff.mp hlim.not_isMin
      exact hβα.not_ge (hlub.2 fun y hy ↦ by rw [hemp] at hy; exact False.elim hy)
  · rcases h with hαx | ⟨hne, hlub⟩
    · exact Order.subset_dirSupClosure x hαx
    · exact Order.mem_dirSupClosure_iff.mpr ⟨x ∩ Set.Iio α, Set.inter_subset_left, hne, hlub⟩

/-- A set `x ∈ largeSubsets κ` is a club in `κ.ord.ToType` if and only if its increasing
enumeration `enumLarge hκ hx` is a normal function. -/
theorem isClub_iff_isNormal_enumLarge (hκ : κ.IsRegular) {x : Set κ.ord.ToType}
    (hx : x ∈ largeSubsets κ) : IsClub x ↔ Order.IsNormal (enumLarge hκ hx) :=
  (Cardinal.isNormal_enumLarge_iff_isClub hκ hx).symm

/-- For regular `κ` and `x ∈ largeSubsets κ`, `Order.dirSupClosure x` is a club in
`κ.ord.ToType`. -/
theorem isClub_dirSupClosure_of_mem_largeSubsets (hκ : κ.IsRegular)
    {x : Set κ.ord.ToType} (hx : x ∈ largeSubsets κ) : IsClub (Order.dirSupClosure x) :=
  ((isCofinal_iff_mk_eq_of_isRegular hκ).mpr hx).isClub_dirSupClosure

/-- For regular `κ` and `x ∈ largeSubsets κ`, `Order.dirSupClosure x ∈ largeSubsets κ`. -/
theorem dirSupClosure_mem_largeSubsets (hκ : κ.IsRegular)
    {x : Set κ.ord.ToType} (hx : x ∈ largeSubsets κ) :
    Order.dirSupClosure x ∈ largeSubsets κ :=
  (isCofinal_iff_mk_eq_of_isRegular hκ).mp
    (isClub_dirSupClosure_of_mem_largeSubsets hκ hx).isCofinal

/-- For regular `κ` and `x ∈ largeSubsets κ`, the increasing enumeration of
`Order.dirSupClosure x` is normal. -/
theorem isNormal_enumLarge_dirSupClosure (hκ : κ.IsRegular)
    {x : Set κ.ord.ToType} (hx : x ∈ largeSubsets κ) :
    Order.IsNormal (enumLarge hκ (dirSupClosure_mem_largeSubsets hκ hx)) :=
  (isNormal_enumLarge_iff_isClub hκ (dirSupClosure_mem_largeSubsets hκ hx)).mpr
    (isClub_dirSupClosure_of_mem_largeSubsets hκ hx)

end ClubClosure

/-! ### 2. Big-interval partitions -/

section BigPartition

private lemma sdiff_Iio_mem_largeSubsets (hκ : κ.IsRegular) {y : Set κ.ord.ToType}
    (hy : y ∈ largeSubsets κ) (δ : κ.ord.ToType) : y \ Set.Iio δ ∈ largeSubsets κ := by
  rw [mem_largeSubsets_iff] at hy ⊢
  refine le_antisymm ((mk_le_mk_of_subset Set.sdiff_subset).trans_eq hy) ?_
  by_contra! hlt
  have hsub : y ⊆ (y \ Set.Iio δ) ∪ Set.Iio δ := fun x hx ↦
    if h : x ∈ Set.Iio δ then Or.inr h else Or.inl ⟨hx, h⟩
  exact ((mk_le_mk_of_subset hsub).trans_lt ((mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt hκ.aleph0_le hlt (mk_Iio_lt_ord_toType δ)))).ne hy

private lemma strictMono_succ_iterate (hκ : κ.IsRegular) (γ : κ.ord.ToType) :
    StrictMono (fun n : ℕ ↦ Order.succ^[n] γ) := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  exact strictMono_nat_of_lt_succ fun n ↦ by
    rw [Function.iterate_succ_apply']; exact Order.lt_succ_of_not_isMax (not_isMax _)

private lemma succ_iterate_lt_of_isSuccLimit {α : κ.ord.ToType}
    (hlim : Order.IsSuccLimit α) {β : κ.ord.ToType} (hβα : β < α) (n : ℕ) :
    Order.succ^[n] β < α := by
  induction n with
  | zero => simpa using hβα
  | succ k ih => rw [Function.iterate_succ_apply']; exact hlim.succ_lt ih

private lemma choose_lt_of_exists_succ (hκ : κ.IsRegular) {α : κ.ord.ToType}
    (h : ∃ β : κ.ord.ToType, Order.succ β = α) : h.choose < α := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have hlt := Order.lt_succ_of_not_isMax (not_isMax h.choose); rwa [h.choose_spec] at hlt

private noncomputable def fourStepFun (hκ : κ.IsRegular) : κ.ord.ToType → κ.ord.ToType := by
  classical
  exact WellFoundedLT.fix fun α ih ↦
    if h : ∃ β, Order.succ β = α then
      Order.succ^[4] (ih h.choose (choose_lt_of_exists_succ hκ h))
    else α

private lemma fourStepFun_succ (hκ : κ.IsRegular) (β : κ.ord.ToType) :
    fourStepFun hκ (Order.succ β) = Order.succ^[4] (fourStepFun hκ β) := by
  classical
  have hfix := WellFoundedLT.fix_eq
    (fun (α : κ.ord.ToType) (ih : ∀ γ < α, κ.ord.ToType) ↦
      if h : ∃ γ, Order.succ γ = α then
        Order.succ^[4] (ih h.choose (choose_lt_of_exists_succ hκ h))
      else α) (Order.succ β)
  change fourStepFun hκ (Order.succ β) = _ at hfix
  have hex : ∃ γ, Order.succ γ = Order.succ β := ⟨β, rfl⟩
  rw [hfix]; simp only [hex, ↓reduceDIte]
  congr 1; exact congrArg (fourStepFun hκ)
    ((strictMono_succ_ord_toType hκ.aleph0_le).injective hex.choose_spec)

private lemma fourStepFun_of_isSuccPrelimit (hκ : κ.IsRegular) {α : κ.ord.ToType}
    (hα : Order.IsSuccPrelimit α) : fourStepFun hκ α = α := by
  classical
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have hfix := WellFoundedLT.fix_eq
    (fun (α : κ.ord.ToType) (ih : ∀ γ < α, κ.ord.ToType) ↦
      if h : ∃ γ, Order.succ γ = α then
        Order.succ^[4] (ih h.choose (choose_lt_of_exists_succ hκ h))
      else α) α
  change fourStepFun hκ α = _ at hfix
  have hnex : ¬ ∃ γ, Order.succ γ = α :=
    fun ⟨γ, hγ⟩ ↦ Order.not_isSuccPrelimit_succ γ (hγ.symm ▸ hα)
  rw [hfix]; simp only [hnex, ↓reduceDIte]

private lemma fourStepFun_lt_of_isSuccLimit (hκ : κ.IsRegular) {α : κ.ord.ToType}
    (hlim : Order.IsSuccLimit α) {β : κ.ord.ToType} (hβα : β < α) :
    fourStepFun hκ β < α := by
  induction β using WellFoundedLT.induction with | ind β IH =>
  by_cases hpre : Order.IsSuccPrelimit β
  · rwa [fourStepFun_of_isSuccPrelimit hκ hpre]
  · have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
    obtain ⟨γ, rfl⟩ := Order.mem_range_succ_of_not_isSuccPrelimit hpre
    rw [fourStepFun_succ hκ γ]
    exact succ_iterate_lt_of_isSuccLimit hlim
      (IH γ (Order.lt_succ_of_not_isMax (not_isMax γ))
        ((Order.lt_succ_of_not_isMax (not_isMax γ)).trans hβα)) 4

private lemma strictMono_fourStepFun (hκ : κ.IsRegular) : StrictMono (fourStepFun hκ) := by
  intro β α hβα
  induction α using WellFoundedLT.induction generalizing β with | ind α IH =>
  by_cases hpre : Order.IsSuccPrelimit α
  · rw [fourStepFun_of_isSuccPrelimit hκ hpre]
    exact fourStepFun_lt_of_isSuccLimit hκ ⟨fun hmin ↦ hβα.not_ge (hmin hβα.le), hpre⟩ hβα
  · have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
    obtain ⟨γ, rfl⟩ := Order.mem_range_succ_of_not_isSuccPrelimit hpre
    rw [fourStepFun_succ hκ γ]
    have hle : fourStepFun hκ β ≤ fourStepFun hκ γ := by
      rcases eq_or_lt_of_le (Order.lt_succ_iff.mp hβα) with rfl | hlt
      · exact le_rfl
      · exact (IH γ (Order.lt_succ_of_not_isMax (not_isMax γ)) hlt).le
    exact hle.trans_lt (strictMono_succ_iterate hκ (fourStepFun hκ γ) (by decide : (0 : ℕ) < 4))

private lemma exists_dom_of_card_Ico_lt_five (hκ : κ.IsRegular)
    {g : κ.ord.ToType → κ.ord.ToType} (hg : Order.IsNormal g)
    {z : Set κ.ord.ToType} (hz : z ∈ largeSubsets κ)
    (hmin : ∀ α, IsMin α → ∀ x ∈ z, g α ≤ x)
    (hsmall : ∀ α, #((z ∩ Set.Ico (g α) (g (Order.succ α)) : Set κ.ord.ToType)) < 5) :
    ∀ α, g α ≤ enumLarge hκ hz (fourStepFun hκ (Order.succ α)) := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  intro α
  induction α using WellFoundedLT.induction with | ind α IH =>
  by_cases hminα : IsMin α
  · exact hmin α hminα _ (enumLarge_mem hκ hz _)
  · by_cases hpre : Order.IsSuccPrelimit α
    · have hlim : Order.IsSuccLimit α := ⟨hminα, hpre⟩
      refine (Order.isNormal_iff.mp hg).2 α hlim _ fun β hβα ↦ (IH β hβα).trans ?_
      exact (strictMono_enumLarge hκ hz).monotone ((strictMono_fourStepFun hκ).monotone
        ((hlim.succ_lt hβα).le.trans (Order.le_succ α)))
    · obtain ⟨β, rfl⟩ := Order.mem_range_succ_of_not_isSuccPrelimit hpre
      have hβ := IH β (Order.lt_succ_of_not_isMax (not_isMax β))
      set γ := fourStepFun hκ (Order.succ β)
      rw [fourStepFun_succ hκ (Order.succ β)]
      by_contra! hlt
      let ψ : ULift.{u} (Fin 5) → ↥(z ∩ Set.Ico (g β) (g (Order.succ β))) := fun k ↦
        ⟨enumLarge hκ hz (Order.succ^[k.down.val] γ), enumLarge_mem hκ hz _,
          hβ.trans ((strictMono_enumLarge hκ hz).monotone
            ((strictMono_succ_iterate hκ γ).monotone (Nat.zero_le k.down.val))),
          ((strictMono_enumLarge hκ hz).monotone ((strictMono_succ_iterate hκ γ).monotone
            (Nat.lt_succ_iff.mp k.down.isLt))).trans_lt hlt⟩
      have hinj : Injective ψ := fun k₁ k₂ hk ↦ by
        have hv : (ψ k₁).1 = (ψ k₂).1 := congrArg Subtype.val hk
        exact ULift.ext <| Fin.ext <| (strictMono_succ_iterate hκ γ).injective
          ((strictMono_enumLarge hκ hz).injective hv)
      have hmk := mk_le_of_injective hinj
      rw [mk_uLift, mk_fin, Cardinal.lift_natCast] at hmk
      exact (hsmall β).not_ge hmk

/-- For a regular cardinal `κ` and a family `Y ⊆ largeSubsets κ` of cardinality
`< kappaDominatingNumber κ`, there exists a strictly increasing `b : κ.ord.ToType → κ.ord.ToType`
such that every `y ∈ Y` intersects `κ`-many half-open intervals `[b α, b (Order.succ α))` in at
least `5` elements. -/
theorem exists_strictMono_card_inter_Ico_ge_five (hκ : κ.IsRegular)
    {Y : Set (Set κ.ord.ToType)} (hYsub : Y ⊆ largeSubsets κ)
    (hYcard : #Y < kappaDominatingNumber κ) :
    ∃ b : κ.ord.ToType → κ.ord.ToType, StrictMono b ∧
      ∀ y ∈ Y,
        #{α : κ.ord.ToType | 5 ≤ #((y ∩ Set.Ico (b α) (b (Order.succ α)) : Set κ.ord.ToType))} =
          κ := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  by_contra! hno
  let Y' : Set (Set κ.ord.ToType) := Set.range fun p : Y × κ.ord.ToType ↦ p.1.1 \ Set.Iio p.2
  have hY'sub : Y' ⊆ largeSubsets κ := by
    rintro _ ⟨⟨⟨y, hy⟩, δ⟩, rfl⟩; exact sdiff_Iio_mem_largeSubsets hκ (hYsub hy) δ
  have hκ_lt_d : κ < kappaDominatingNumber κ :=
    (kappa_lt_kappaBoundingNumber hκ).trans_le (kappaBoundingNumber_le_kappaDominatingNumber hκ)
  have hY'card : #Y' < kappaDominatingNumber κ := by
    have h1 : #Y' ≤ #(Y × κ.ord.ToType) := mk_range_le
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType] at h1
    exact h1.trans_lt (Cardinal.mul_lt_of_lt (hκ.aleph0_le.trans hκ_lt_d.le) hYcard hκ_lt_d)
  have hY'bad : ∀ b : κ.ord.ToType → κ.ord.ToType, StrictMono b →
      ∃ z ∈ Y', (∀ α, IsMin α → ∀ x ∈ z, b α ≤ x) ∧
        ∀ α, #((z ∩ Set.Ico (b α) (b (Order.succ α)) : Set κ.ord.ToType)) < 5 := fun b hb ↦ by
    obtain ⟨y, hyY, hne⟩ := hno b hb
    obtain ⟨ξ, hξ⟩ := (bddAbove_iff_mk_lt_of_isRegular hκ).mpr
      (lt_of_le_of_ne ((mk_set_le _).trans_eq (mk_ord_toType κ)) hne)
    let α₀ := Order.succ ξ
    refine ⟨y \ Set.Iio (b α₀), ⟨⟨⟨y, hyY⟩, b α₀⟩, rfl⟩,
      fun α hmin x hx ↦ (hb.monotone (hmin.isBot α₀)).trans (not_lt.mp hx.2), fun α ↦ ?_⟩
    by_cases hα : α < α₀
    · have hemp : (y \ Set.Iio (b α₀)) ∩ Set.Ico (b α) (b (Order.succ α)) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Iio, Set.mem_Ico,
          Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun hx _ ↦ (hb.monotone (Order.succ_le_of_lt hα)).trans hx.2
      rw [hemp, Cardinal.mk_eq_zero]; norm_num
    · have hgt : ξ < α := (Order.lt_succ_of_not_isMax (not_isMax ξ)).trans_le (not_lt.mp hα)
      exact (mk_le_mk_of_subset (Set.inter_subset_inter_left _ Set.sdiff_subset)).trans_lt
        (lt_of_not_ge fun h5 ↦ hgt.not_ge (hξ h5))
  let ψ : Y' → κ.ord.ToType → κ.ord.ToType := fun z α ↦
    enumLarge hκ (hY'sub z.2) (fourStepFun hκ (Order.succ (Order.succ α)))
  exact not_isDominatingModSmall_of_card_lt_kappaDominatingNumber
    (mk_range_le.trans_lt hY'card) <|
    (isDominatingModSmall_iff_forall_strictMono hκ).mpr fun a ha ↦ by
      obtain ⟨g, hg_norm, hg_succ⟩ := exists_isNormal_le_on_succ hκ a
      obtain ⟨z, hzY', hz_min, hz_small⟩ := hY'bad g hg_norm.strictMono
      have hg_dom := exists_dom_of_card_Ico_lt_five hκ hg_norm (hY'sub hzY') hz_min hz_small
      refine ⟨ψ ⟨z, hzY'⟩, Set.mem_range_self _, leModSmall_of_le hκ.pos fun α ↦ ?_⟩
      calc a α ≤ a (Order.succ α) := ha.monotone (Order.le_succ α)
        _ ≤ g (Order.succ α) := hg_succ (Order.succ α) (Order.not_isSuccPrelimit_succ α)
        _ ≤ ψ ⟨z, hzY'⟩ α := hg_dom (Order.succ α)

/-- For a regular cardinal `κ` and a family `Y ⊆ largeSubsets κ` of cardinality
`< kappaDominatingNumber κ`, there exists a strictly increasing `b : κ.ord.ToType → κ.ord.ToType`
such that every `y ∈ Y` intersects `κ`-many open intervals `(b α, b (Order.succ α))` in at least
`4` elements. -/
theorem exists_strictMono_card_inter_Ioo_ge_four (hκ : κ.IsRegular)
    {Y : Set (Set κ.ord.ToType)} (hYsub : Y ⊆ largeSubsets κ)
    (hYcard : #Y < kappaDominatingNumber κ) :
    ∃ b : κ.ord.ToType → κ.ord.ToType, StrictMono b ∧
      ∀ y ∈ Y,
        #{α : κ.ord.ToType | 4 ≤ #((y ∩ Set.Ioo (b α) (b (Order.succ α)) : Set κ.ord.ToType))} =
          κ := by
  obtain ⟨b, hb, hbig⟩ := exists_strictMono_card_inter_Ico_ge_five hκ hYsub hYcard
  refine ⟨b, hb, fun y hyY ↦ le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType κ)) ?_⟩
  refine (hbig y hyY).symm.trans_le (mk_le_mk_of_subset fun α hα ↦ ?_)
  have hsub : y ∩ Set.Ico (b α) (b (Order.succ α)) ⊆
      (y ∩ Set.Ioo (b α) (b (Order.succ α))) ∪ {b α} := fun x ⟨hxy, hge, hlt⟩ ↦ by
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact Or.inr rfl
    · exact Or.inl ⟨hxy, hgt, hlt⟩
  have hle : (5 : Cardinal.{u}) ≤
      #((y ∩ Set.Ioo (b α) (b (Order.succ α)) : Set κ.ord.ToType)) + 1 :=
    hα.trans ((mk_le_mk_of_subset hsub).trans
      ((mk_union_le _ _).trans_eq (by rw [mk_singleton])))
  change 4 ≤ #((y ∩ Set.Ioo (b α) (b (Order.succ α)) : Set κ.ord.ToType))
  by_contra! hlt4
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (hlt4.trans (Cardinal.natCast_lt_aleph0 (n := 4)))
  rw [hn] at hlt4 hle
  have hn4 : n < 4 := by exact_mod_cast hlt4
  have h5 : (5 : ℕ) ≤ n + 1 := by exact_mod_cast hle
  omega

end BigPartition

/-! ### 3. Iterated jump function and block quotients -/

section IterJumpAndBlockQuot

/-- The transfinite iterated jump function `iterJump hκ y` ($\tilde{y}$) associated to
`y : κ.ord.ToType → κ.ord.ToType` for regular `κ`: `iterJump hκ y ⊥ = Order.succ (y ⊥)`,
`iterJump hκ y (Order.succ β) = Order.succ (y (iterJump hκ y β))`, and at a limit `α`,
`iterJump hκ y α = max (y α) (⨆ β < α, iterJump hκ y β)`. -/
noncomputable def iterJump (hκ : κ.IsRegular) (y : κ.ord.ToType → κ.ord.ToType) :
    κ.ord.ToType → κ.ord.ToType := by
  classical
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have : Nonempty κ.ord.ToType := nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  exact WellFoundedLT.fix fun α ih ↦
    if IsMin α then Order.succ (y α)
    else if h : ∃ β, Order.succ β = α then
      Order.succ (y (ih h.choose (by
        have hlt := Order.lt_succ_of_not_isMax (not_isMax h.choose); rwa [h.choose_spec] at hlt)))
    else max (y α) (sSup (Set.range fun β : Set.Iio α ↦ ih β.1 β.2))

private lemma iterJump_fix_eq (hκ : κ.IsRegular) (y : κ.ord.ToType → κ.ord.ToType)
    (α : κ.ord.ToType) :
    let := nonempty_ord_toType_of_isRegular hκ
    let := WellFoundedLT.toOrderBot κ.ord.ToType
    let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
    let := Classical.propDecidable
    iterJump hκ y α =
      if IsMin α then Order.succ (y α)
      else if h : ∃ β, Order.succ β = α then
        Order.succ (y (iterJump hκ y h.choose))
      else max (y α) (sSup (Set.range fun β : Set.Iio α ↦ iterJump hκ y β.1)) := by
  classical
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have : Nonempty κ.ord.ToType := nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  exact WellFoundedLT.fix_eq
    (fun (α : κ.ord.ToType) (ih : ∀ β < α, κ.ord.ToType) ↦
      if IsMin α then Order.succ (y α)
      else if h : ∃ β, Order.succ β = α then
        Order.succ (y (ih h.choose (by
          have hlt := Order.lt_succ_of_not_isMax (not_isMax h.choose)
          rwa [h.choose_spec] at hlt)))
      else max (y α) (sSup (Set.range fun β : Set.Iio α ↦ ih β.1 β.2))) α

/-- Evaluation of `iterJump` at the minimum element of `κ.ord.ToType`. -/
theorem iterJump_bot (hκ : κ.IsRegular) (y : κ.ord.ToType → κ.ord.ToType)
    {α : κ.ord.ToType} (hα : IsMin α) :
    iterJump hκ y α = Order.succ (y α) := by
  classical
  have h := iterJump_fix_eq hκ y α; dsimp only at h
  rw [h]; simp only [hα, ↓reduceIte]

/-- Evaluation of `iterJump` at successor elements:
`iterJump hκ y (Order.succ β) = Order.succ (y (iterJump hκ y β))`. -/
theorem iterJump_succ (hκ : κ.IsRegular) (y : κ.ord.ToType → κ.ord.ToType)
    (β : κ.ord.ToType) :
    iterJump hκ y (Order.succ β) = Order.succ (y (iterJump hκ y β)) := by
  classical
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have h := iterJump_fix_eq hκ y (Order.succ β); dsimp only at h
  have hnmin : ¬ IsMin (Order.succ β) := fun hmin ↦
    (Order.lt_succ_of_not_isMax (not_isMax β)).not_ge (hmin (Order.le_succ β))
  have hex : ∃ γ, Order.succ γ = Order.succ β := ⟨β, rfl⟩
  rw [h]; simp only [hnmin, ↓reduceIte, hex, ↓reduceDIte]
  rw [(strictMono_succ_ord_toType hκ.aleph0_le).injective hex.choose_spec]

/-- Evaluation of `iterJump` at a limit element `α`: `iterJump hκ y α` is the least upper bound
of `insert (y α) (iterJump hκ y '' Set.Iio α)`. -/
theorem iterJump_limit (hκ : κ.IsRegular) (y : κ.ord.ToType → κ.ord.ToType)
    {α : κ.ord.ToType} (hlim : Order.IsSuccLimit α) :
    IsLUB (insert (y α) (iterJump hκ y '' Set.Iio α)) (iterJump hκ y α) := by
  classical
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have : Nonempty κ.ord.ToType := nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  have h := iterJump_fix_eq hκ y α; dsimp only at h
  have hnex : ¬ ∃ β, Order.succ β = α := fun ⟨β, hβ⟩ ↦
    Order.not_isSuccPrelimit_succ β (hβ.symm ▸ hlim.isSuccPrelimit)
  rw [h]; simp only [hlim.not_isMin, ↓reduceIte, hnex, ↓reduceDIte]
  have hne : (Set.range fun β : Set.Iio α ↦ iterJump hκ y β.1).Nonempty := by
    obtain ⟨β₀, hβ₀⟩ := not_isMin_iff.mp hlim.not_isMin
    exact ⟨iterJump hκ y β₀, ⟨β₀, hβ₀⟩, rfl⟩
  have hbdd : BddAbove (Set.range fun β : Set.Iio α ↦ iterJump hκ y β.1) :=
    (bddAbove_iff_mk_lt_of_isRegular hκ).mpr (mk_range_le.trans_lt (mk_Iio_lt_ord_toType α))
  refine ⟨?_, fun u hu ↦ max_le (hu (Set.mem_insert _ _)) (csSup_le hne ?_)⟩
  · rintro z (rfl | ⟨β, hβα, rfl⟩)
    · exact le_max_left _ _
    · exact (le_csSup hbdd ⟨⟨β, hβα⟩, rfl⟩).trans (le_max_right _ _)
  · rintro _ ⟨⟨β, hβα⟩, rfl⟩; exact hu (Set.mem_insert_of_mem _ ⟨β, hβα, rfl⟩)

/-- For regular `κ` and strictly monotone `y`, `iterJump hκ y` is strictly monotone. -/
theorem strictMono_iterJump (hκ : κ.IsRegular) {y : κ.ord.ToType → κ.ord.ToType}
    (hy : StrictMono y) : StrictMono (iterJump hκ y) := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have hstep : ∀ γ, iterJump hκ y γ < iterJump hκ y (Order.succ γ) := fun γ ↦ by
    rw [iterJump_succ hκ y γ]
    exact (hy.id_le (iterJump hκ y γ)).trans_lt (Order.lt_succ_of_not_isMax (not_isMax _))
  intro β α hβα
  induction α using WellFoundedLT.induction generalizing β with | ind α IH =>
  by_cases hpre : Order.IsSuccPrelimit α
  · have hlim : Order.IsSuccLimit α := ⟨fun hmin ↦ hβα.not_ge (hmin hβα.le), hpre⟩
    exact (hstep β).trans_le ((iterJump_limit hκ y hlim).1
      (Set.mem_insert_of_mem _ ⟨Order.succ β, hlim.succ_lt hβα, rfl⟩))
  · obtain ⟨γ, rfl⟩ := Order.mem_range_succ_of_not_isSuccPrelimit hpre
    rcases eq_or_lt_of_le (Order.lt_succ_iff.mp hβα) with rfl | hlt
    · exact hstep β
    · exact (IH γ (Order.lt_succ_of_not_isMax (not_isMax γ)) hlt).trans (hstep γ)

private lemma le_and_lt_iterJump (hκ : κ.IsRegular) {y : κ.ord.ToType → κ.ord.ToType}
    (hy : StrictMono y) (hysucc : Set.range y ⊆ succOrdSet κ) (α : κ.ord.ToType) :
    y α ≤ iterJump hκ y α ∧ α < iterJump hκ y α := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  induction α using WellFoundedLT.induction with | ind α IH =>
  by_cases hmin : IsMin α
  · rw [iterJump_bot hκ y hmin]
    exact ⟨Order.le_succ (y α),
      (hy.id_le α).trans_lt (Order.lt_succ_of_not_isMax (not_isMax (y α)))⟩
  · by_cases hpre : Order.IsSuccPrelimit α
    · have hyle : y α ≤ iterJump hκ y α :=
        (iterJump_limit hκ y ⟨hmin, hpre⟩).1 (Set.mem_insert _ _)
      exact ⟨hyle, (lt_of_le_of_ne (hy.id_le α) fun heq ↦ hysucc ⟨α, rfl⟩ (heq ▸ hpre)).trans_le
        hyle⟩
    · obtain ⟨β, rfl⟩ := Order.mem_range_succ_of_not_isSuccPrelimit hpre
      have hβlt := (IH β (Order.lt_succ_of_not_isMax (not_isMax β))).2
      rw [iterJump_succ hκ y β]
      have hyle : y (Order.succ β) < Order.succ (y (iterJump hκ y β)) :=
        (hy.monotone (Order.succ_le_of_lt hβlt)).trans_lt
          (Order.lt_succ_of_not_isMax (not_isMax _))
      exact ⟨hyle.le, (hy.id_le (Order.succ β)).trans_lt hyle⟩

/-- For regular `κ`, strictly monotone `y`, and `Set.range y ⊆ succOrdSet κ`,
`y α ≤ iterJump hκ y α` for all `α`. -/
theorem le_iterJump (hκ : κ.IsRegular) {y : κ.ord.ToType → κ.ord.ToType}
    (hy : StrictMono y) (hysucc : Set.range y ⊆ succOrdSet κ) (α : κ.ord.ToType) :
    y α ≤ iterJump hκ y α :=
  (le_and_lt_iterJump hκ hy hysucc α).1

/-- For regular `κ`, strictly monotone `y`, and `Set.range y ⊆ succOrdSet κ`,
`α < iterJump hκ y α` for all `α`. -/
theorem lt_iterJump (hκ : κ.IsRegular) {y : κ.ord.ToType → κ.ord.ToType}
    (hy : StrictMono y) (hysucc : Set.range y ⊆ succOrdSet κ) (α : κ.ord.ToType) :
    α < iterJump hκ y α :=
  (le_and_lt_iterJump hκ hy hysucc α).2

/-- The block quotient `x / a` consisting of all indices `α` whose half-open block
`[a α, a (Order.succ α))` meets `x`. -/
def blockQuot (x : Set κ.ord.ToType) (a : κ.ord.ToType → κ.ord.ToType) : Set κ.ord.ToType :=
  {α : κ.ord.ToType | (x ∩ Set.Ico (a α) (a (Order.succ α))).Nonempty}

/-- Unfolding equation for `blockQuot`. -/
theorem blockQuot_def (x : Set κ.ord.ToType) (a : κ.ord.ToType → κ.ord.ToType) :
    blockQuot x a = {α : κ.ord.ToType | (x ∩ Set.Ico (a α) (a (Order.succ α))).Nonempty} := by
  rfl

/-- Membership characterization of `blockQuot`. -/
@[simp, grind =]
theorem mem_blockQuot_iff {x : Set κ.ord.ToType} {a : κ.ord.ToType → κ.ord.ToType}
    {α : κ.ord.ToType} :
    α ∈ blockQuot x a ↔ (x ∩ Set.Ico (a α) (a (Order.succ α))).Nonempty := by
  rfl

/-- For regular `κ`, `x ∈ largeSubsets κ`, and normal `a`, the block quotient `blockQuot x a`
lies in `largeSubsets κ`. -/
theorem blockQuot_mem_largeSubsets (hκ : κ.IsRegular) {x : Set κ.ord.ToType}
    (hx : x ∈ largeSubsets κ) {a : κ.ord.ToType → κ.ord.ToType} (ha : Order.IsNormal a) :
    blockQuot x a ∈ largeSubsets κ := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  refine (isCofinal_iff_mk_eq_of_isRegular hκ).mp fun γ ↦ ?_
  obtain ⟨ξ, hξx, hγξ⟩ := (isCofinal_iff_mk_eq_of_isRegular hκ).mpr hx (a γ)
  have hne : {β : κ.ord.ToType | ξ < a β}.Nonempty :=
    ⟨Order.succ ξ, (Order.lt_succ_of_not_isMax (not_isMax ξ)).trans_le
      (ha.strictMono.id_le (Order.succ ξ))⟩
  let β₀ := WellFounded.min wellFounded_lt {β : κ.ord.ToType | ξ < a β} hne
  have hβ₀_gt : ξ < a β₀ := WellFounded.min_mem wellFounded_lt _ hne
  have hβ₀_min : ∀ δ < β₀, a δ ≤ ξ := fun δ hδ ↦
    le_of_not_gt fun hlt ↦ WellFounded.not_lt_min wellFounded_lt _ hlt hδ
  have hnpre : ¬ Order.IsSuccPrelimit β₀ := fun hpre ↦ by
    by_cases hmin : IsMin β₀
    · exact hβ₀_gt.not_ge ((ha.strictMono.monotone (hmin.isBot γ)).trans hγξ)
    · exact hβ₀_gt.not_ge ((Order.isNormal_iff.mp ha).2 β₀ ⟨hmin, hpre⟩ ξ hβ₀_min)
  obtain ⟨α, hαeq⟩ := Order.mem_range_succ_of_not_isSuccPrelimit hnpre
  have hαlt : α < β₀ := hαeq ▸ Order.lt_succ_of_not_isMax (not_isMax α)
  exact ⟨α, mem_blockQuot_iff.mpr ⟨ξ, hξx, hβ₀_min α hαlt, hαeq ▸ hβ₀_gt⟩,
    Order.lt_succ_iff.mp (ha.strictMono.lt_iff_lt.mp (hγξ.trans_lt (hαeq ▸ hβ₀_gt)))⟩

end IterJumpAndBlockQuot

/-! ### 4. Relationship between `a` and `Order.dirSupClosure a` -/

section ClosureRelationship

/-- If the enumerations of `a` and `Order.dirSupClosure a` agree at `(α, α')`, then they also
agree at `(Order.succ α, Order.succ α')`. -/
theorem enumLarge_succ_eq_of_eq_dirSupClosure (hκ : κ.IsRegular)
    {a : Set κ.ord.ToType} (ha : a ∈ largeSubsets κ) {α α' : κ.ord.ToType}
    (heq : enumLarge hκ ha α = enumLarge hκ (dirSupClosure_mem_largeSubsets hκ ha) α') :
    enumLarge hκ ha (Order.succ α) =
      enumLarge hκ (dirSupClosure_mem_largeSubsets hκ ha) (Order.succ α') := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  set haBar := dirSupClosure_mem_largeSubsets hκ ha
  set e := enumLarge hκ ha; set eBar := enumLarge hκ haBar
  have hle₁ : eBar (Order.succ α') ≤ e (Order.succ α) := by
    have hmem : e (Order.succ α) ∈ Set.range eBar := by
      rw [range_enumLarge]
      exact Order.subset_dirSupClosure a (enumLarge_mem hκ ha (Order.succ α))
    obtain ⟨δ, hδ⟩ := hmem
    have hlt_val : eBar α' < eBar δ := by
      rw [← heq, hδ]; exact strictMono_enumLarge hκ ha (Order.lt_succ_of_not_isMax (not_isMax α))
    exact hδ ▸ (strictMono_enumLarge hκ haBar).monotone
      (Order.succ_le_of_lt ((strictMono_enumLarge hκ haBar).lt_iff_lt.mp hlt_val))
  refine le_antisymm ?_ hle₁
  by_contra! hlt
  set γ := eBar (Order.succ α')
  have hγgt : e α < γ := by
    rw [heq]; exact strictMono_enumLarge hκ haBar (Order.lt_succ_of_not_isMax (not_isMax α'))
  have hγcl : γ ∈ Order.dirSupClosure a := enumLarge_mem hκ haBar (Order.succ α')
  rcases mem_dirSupClosure_ord_iff.mp hγcl with hγa | ⟨_, hlub⟩
  · rw [← range_enumLarge hκ ha] at hγa
    obtain ⟨δ, hδ⟩ := hγa
    exact (Order.succ_le_of_lt ((strictMono_enumLarge hκ ha).lt_iff_lt.mp (hδ ▸ hγgt))).not_gt
      ((strictMono_enumLarge hκ ha).lt_iff_lt.mp (hδ ▸ hlt))
  · refine hγgt.not_ge (hlub.2 fun x ⟨hxa, hxγ⟩ ↦ ?_)
    rw [← range_enumLarge hκ ha] at hxa
    obtain ⟨δ, rfl⟩ := hxa
    exact (strictMono_enumLarge hκ ha).monotone
      (Order.lt_succ_iff.mp ((strictMono_enumLarge hκ ha).lt_iff_lt.mp (hxγ.trans hlt)))

/-- Every successor-indexed value of the enumeration of `Order.dirSupClosure a` belongs to `a`. -/
theorem enumLarge_dirSupClosure_succ_mem (hκ : κ.IsRegular)
    {a : Set κ.ord.ToType} (ha : a ∈ largeSubsets κ) (α : κ.ord.ToType) :
    enumLarge hκ (dirSupClosure_mem_largeSubsets hκ ha) (Order.succ α) ∈ a := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  set haBar := dirSupClosure_mem_largeSubsets hκ ha
  set eBar := enumLarge hκ haBar; set γ := eBar (Order.succ α)
  by_contra hnot
  have hlub : IsLUB (a ∩ Set.Iio γ) γ :=
    ((mem_dirSupClosure_ord_iff.mp (enumLarge_mem hκ haBar (Order.succ α))).resolve_left hnot).2
  have hex : ∃ x ∈ a ∩ Set.Iio γ, eBar α < x := by
    by_contra! hall
    exact (strictMono_enumLarge hκ haBar (Order.lt_succ_of_not_isMax (not_isMax α))).not_ge
      (hlub.2 hall)
  obtain ⟨x, ⟨hxa, hxγ⟩, hαx⟩ := hex
  have hxbar : x ∈ Set.range eBar := by
    rw [range_enumLarge]; exact Order.subset_dirSupClosure a hxa
  obtain ⟨δ, rfl⟩ := hxbar
  exact (Order.succ_le_of_lt ((strictMono_enumLarge hκ haBar).lt_iff_lt.mp hαx)).not_gt
    ((strictMono_enumLarge hκ haBar).lt_iff_lt.mp hxγ)

end ClosureRelationship

end Papers.arxiv_2606_16937
