module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02132.MinimalSets

/-!
# Subgroup Lifting Lemma for Non-Minimality of $\mathcal{A}(G)$

Formalizes the generalized subgroup lifting lemma and Lemma 3.4 of
Guoqing Wang, *The universal zero-sum invariant and weighted zero-sum for infinite abelian groups
II* (`arXiv:2607.02132v1`), together with reusable tuple-atom helpers. All declarations live
strictly inside `namespace Papers.arxiv_2607_02132` under standard Lean axioms.

## Main declarations

* `exists_minimalZeroSum_cons_ne_of_notMem`: when $\Sigma(W) = G$ and $x \notin W$, $x ::ₘ W$
  admits a minimal zero-sum submultiset distinct from $W$.
* `isMinimalZeroSum_ofFn_of_forall_finset`: index-set criterion for `IsMinimalZeroSum (ofFn w)`.
* `ofFn_le_ofFn_of_embedding`: submultiset comparison for `ofFn` via an index embedding.
* `universalZeroSumInvariant_sdiff_eq_davenportConstant_of_subgroup`: generalized subgroup lifting
  lemma for $\mathsf{d}_{\mathcal{A}(G) \setminus \{W\}}(G) = \mathrm{D}(G)$.
* `universalZeroSumInvariant_sdiff_eq_davenportConstant_of_injective`: injective-homomorphism form
  of the generalized lifting lemma.
* `universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one`: Lemma 3.4, the $|W| =
  \mathrm{D}(H) - 1$ lifting criterion.
* `universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one_injective`:
  injective-homomorphism form of Lemma 3.4.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`, Section 3):
* Lemma 3.4 —
  `universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one`,
  `universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one_injective`,
  generalized in `universalZeroSumInvariant_sdiff_eq_davenportConstant_of_subgroup` and
  `universalZeroSumInvariant_sdiff_eq_davenportConstant_of_injective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup

section LiftingHelpers

private def liftToAddSubgroup {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (S : Multiset G) (hS : ∀ x ∈ S, x ∈ H) : Multiset H :=
  S.attach.map fun x ↦ (⟨x.1, hS x.1 x.2⟩ : H)

/-- If $W \in \mathcal{A}(G)$ has full subsequence sums $\Sigma(W) = G$ and $x \notin W$, then
$x ::ₘ W$ contains a minimal zero-sum submultiset distinct from $W$. -/
theorem exists_minimalZeroSum_cons_ne_of_notMem {G : Type*} [AddCommGroup G]
    {W : Multiset G} (hW : W ∈ minimalZeroSumSequences G) (hsums : subseqSums W = Set.univ)
    {x : G} (hx : x ∉ W) :
    ∃ U ≤ x ::ₘ W, IsMinimalZeroSum U ∧ U ≠ W := by
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨{0}, Multiset.singleton_le.mpr (Multiset.mem_cons_self 0 W),
      isMinimalZeroSum_singleton_iff.mpr rfl, fun h0 ↦ hx (h0 ▸ Multiset.mem_singleton_self 0)⟩
  · have hneg : -x ∈ subseqSums W := by rw [hsums]; trivial
    obtain ⟨V, hVW, _, hVsum⟩ := mem_subseqSums.mp hneg
    have hcons_sum : (x ::ₘ V).sum = 0 := by
      rw [Multiset.sum_cons, hVsum, add_neg_cancel]
    obtain ⟨U, hUV, hUmin⟩ := exists_minimalZeroSum_le Multiset.cons_ne_zero hcons_sum
    refine ⟨U, hUV.trans (Multiset.cons_le_cons x hVW), hUmin, fun hUW ↦ ?_⟩
    have hxU : x ∉ U := fun h ↦ hx (hUW ▸ h)
    have hVW_eq : V = W := le_antisymm hVW (hUW ▸ (Multiset.le_cons_of_notMem hxU).mp hUV)
    have hWsum : W.sum = 0 := (mem_minimalZeroSumSequences.mp hW).sum_eq_zero
    rw [hVW_eq, hWsum] at hVsum
    exact hx0 (neg_eq_zero.mp hVsum.symm)

/-- Index-subset criterion for `IsMinimalZeroSum (ofFn w)`. -/
theorem isMinimalZeroSum_ofFn_of_forall_finset {K : Type*} [AddCommGroup K]
    {n : ℕ} (hn : 0 < n) (w : Fin n → K) (hsum : ∑ i : Fin n, w i = 0)
    (hmin : ∀ S : Finset (Fin n), S.Nonempty → ∑ i ∈ S, w i = 0 → S = Finset.univ) :
    IsMinimalZeroSum (ofFn w) := by
  refine isMinimalZeroSum_iff.mpr ⟨?_, by simpa using hsum, fun U hU hUne hUsum ↦ ?_⟩
  · intro h0
    have hc := congrArg Multiset.card h0
    rw [card_ofFn, Multiset.card_zero] at hc
    omega
  · obtain ⟨S, rfl⟩ := le_ofFn_iff.mp hU
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hUne)
    rw [hmin S hSne (by simpa using hUsum), ofFn_eq_univ_val_map]

/-- An index embedding matching entries yields a submultiset relation on `ofFn`. -/
theorem ofFn_le_ofFn_of_embedding {α : Type*} {m n : ℕ} {u : Fin m → α} {v : Fin n → α}
    (f : Fin m ↪ Fin n) (hf : ∀ i, v (f i) = u i) : ofFn u ≤ ofFn v := by
  rw [ofFn_eq_univ_val_map, ofFn_eq_univ_val_map]
  have hmap : (Finset.univ : Finset (Fin m)).val.map u =
      ((Finset.univ.map f).val).map v := by
    rw [Finset.map_val, Multiset.map_map]
    exact congrArg (Multiset.map · Finset.univ.val) (funext fun i ↦ (hf i).symm)
  rw [hmap]
  exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ _))

end LiftingHelpers

section LiftingLemmas

private lemma universalZeroSumInvariant_sdiff_eq_davenportConstant_of_nonisolatable
    {H : Type*} [AddCommGroup H] [Finite H] {W : Multiset H}
    (hcard : W.card = davenportConstant H - 1)
    (hnoniso : ∀ x : H, ∃ U ≤ x ::ₘ W, IsMinimalZeroSum U ∧ U ≠ W) :
    universalZeroSumInvariant H (minimalZeroSumSequences H \ {W}) =
      (davenportConstant H : ℕ∞) := by
  have hge : (davenportConstant H : ℕ∞) ≤
      universalZeroSumInvariant H (minimalZeroSumSequences H \ {W}) := by
    rw [← universalZeroSumInvariant_minimalZeroSumSequences H]
    exact universalZeroSumInvariant_anti Set.sdiff_subset
  refine le_antisymm ?_ hge
  rw [universalZeroSumInvariant_le_natCast_iff (davenportConstant_pos H)]
  intro T hT
  by_cases hWT : W ≤ T
  · obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hWT
    have hRcard : R.card = 1 := by
      have h1 := congrArg Multiset.card hR
      rw [hT, Multiset.card_add, hcard] at h1
      have hpos := davenportConstant_pos H
      omega
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hRcard
    rw [add_comm, Multiset.singleton_add] at hR
    obtain ⟨U, hUle, hUmin, hUne⟩ := hnoniso x
    exact ⟨U, hR ▸ hUle, mem_minimalZeroSumSequences.mpr hUmin, hUne⟩
  · obtain ⟨U, hUT, hUmin⟩ := exists_le_mem_of_universalZeroSumInvariant_le
      (universalZeroSumInvariant_minimalZeroSumSequences H).le hT
    exact ⟨U, hUT, hUmin, fun heq ↦ hWT (heq ▸ hUT)⟩

/-- **Generalized subgroup lifting lemma**: if $H \le G$ is a subgroup of a finite abelian group
$G$ and $W \in \mathcal{A}(H)$ satisfies $\Sigma(W) = H$ and
$\mathsf{d}_{\mathcal{A}(H) \setminus \{W\}}(H) = \mathrm{D}(H)$, then removing $W$ (viewed
inside $G$) from $\mathcal{A}(G)$ preserves the Davenport threshold:
$\mathsf{d}_{\mathcal{A}(G) \setminus \{W\}}(G) = \mathrm{D}(G)$. -/
theorem universalZeroSumInvariant_sdiff_eq_davenportConstant_of_subgroup
    {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G) {W : Multiset H}
    (hW : W ∈ minimalZeroSumSequences H) (hsums : subseqSums W = Set.univ)
    (hno : universalZeroSumInvariant H (minimalZeroSumSequences H \ {W}) =
      (davenportConstant H : ℕ∞)) :
    universalZeroSumInvariant G (minimalZeroSumSequences G \ {W.map H.subtype}) =
      (davenportConstant G : ℕ∞) := by
  classical
  have hge : (davenportConstant G : ℕ∞) ≤
      universalZeroSumInvariant G (minimalZeroSumSequences G \ {W.map H.subtype}) := by
    rw [← universalZeroSumInvariant_minimalZeroSumSequences G]
    exact universalZeroSumInvariant_anti Set.sdiff_subset
  refine le_antisymm ?_ hge
  rw [universalZeroSumInvariant_le_natCast_iff (davenportConstant_pos G)]
  intro T hT
  by_cases hWT : W.map H.subtype ≤ T
  · obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hWT
    let RH : Multiset G := R.filter (· ∈ H)
    let Rout : Multiset G := R.filter (· ∉ H)
    have hRsplit : RH + Rout = R := by
      ext x; by_cases hx : x ∈ H <;> simp [RH, Rout, hx]
    have hRH_mem : ∀ x ∈ RH, x ∈ H := fun x hx ↦ (Multiset.mem_filter.mp hx).2
    have hRout_notMem : ∀ x ∈ Rout, x ∉ H := fun x hx ↦ (Multiset.mem_filter.mp hx).2
    let RH' : Multiset H := liftToAddSubgroup H RH hRH_mem
    have hRH'_card : RH'.card = RH.card := by simp [RH', liftToAddSubgroup]
    have hRH'_map : RH'.map H.subtype = RH := by
      change (liftToAddSubgroup H RH hRH_mem).map H.subtype = RH
      rw [liftToAddSubgroup, Multiset.map_map]
      exact Multiset.attach_map_val RH
    have hTcard : W.card + RH.card + Rout.card = davenportConstant G := by
      have h1 : T.card = (W.map H.subtype).card + R.card := by rw [hR, Multiset.card_add]
      have h2 : R.card = RH.card + Rout.card := by rw [← hRsplit, Multiset.card_add]
      simp only [Multiset.card_map] at h1; omega
    by_cases hHcard : davenportConstant H ≤ W.card + RH'.card
    · obtain ⟨S', hS'le, hS'card⟩ := exists_le_card_eq (T := W + RH') (by simpa using hHcard)
      obtain ⟨U', hU'le, hU'min, hU'ne⟩ :=
        exists_le_mem_of_universalZeroSumInvariant_le hno.le hS'card
      refine ⟨U'.map H.subtype, ?_, ?_, ?_⟩
      · calc U'.map H.subtype
            ≤ S'.map H.subtype := Multiset.map_le_map hU'le
          _ ≤ (W + RH').map H.subtype := Multiset.map_le_map hS'le
          _ = W.map H.subtype + RH := by rw [Multiset.map_add, hRH'_map]
          _ ≤ W.map H.subtype + (RH + Rout) :=
            add_le_add_right (Multiset.le_add_right RH Rout) _
          _ = T := by rw [hRsplit, ← hR]
      · exact mem_minimalZeroSumSequences.mpr
          ((isMinimalZeroSum_map_subtype_iff H).mpr (mem_minimalZeroSumSequences.mp hU'min))
      · exact fun heq ↦ hU'ne (Multiset.map_injective H.subtype_injective heq)
    · have hquot_le : davenportConstant (G ⧸ H) ≤ Rout.card := by
        have h1 := add_davenportConstant_sub_one_le H
        have h2 := davenportConstant_pos H
        have h3 := davenportConstant_pos (G ⧸ H)
        omega
      let π := QuotientAddGroup.mk' H
      obtain ⟨Q₀, hQ₀le, hQ₀card⟩ := exists_le_card_eq (T := Rout.map π) (by simpa using hquot_le)
      obtain ⟨Q, hQle, hQmin⟩ := exists_le_mem_of_universalZeroSumInvariant_le
        (universalZeroSumInvariant_minimalZeroSumSequences (G ⧸ H)).le hQ₀card
      obtain ⟨Y₀, hY₀le, hY₀map⟩ := exists_le_and_map_eq (hQle.trans hQ₀le)
      have hQmin' := mem_minimalZeroSumSequences.mp hQmin
      have hY₀ne : Y₀ ≠ 0 := fun h0 ↦ hQmin'.ne_zero (by rw [← hY₀map, h0, Multiset.map_zero])
      have hY₀mem : Y₀.sum ∈ H := by
        rw [← QuotientAddGroup.eq_zero_iff]
        change π Y₀.sum = 0
        rw [map_multiset_sum π Y₀, hY₀map, hQmin'.sum_eq_zero]
      have hexY : ∃ n : ℕ, ∃ Y ≤ Rout, Y ≠ 0 ∧ Y.sum ∈ H ∧ Y.card = n :=
        ⟨Y₀.card, Y₀, hY₀le, hY₀ne, hY₀mem, rfl⟩
      obtain ⟨Y, hYle, hYne, hYmem, hYcard⟩ := Nat.find_spec hexY
      have hYmin : ∀ Y' ≤ Y, Y' ≠ 0 → Y'.sum ∈ H → Y' = Y := fun Y' h1 h2 h3 ↦
        Multiset.eq_of_le_of_card_le h1
          (hYcard ▸ Nat.find_min' hexY ⟨Y', h1.trans hYle, h2, h3, rfl⟩)
      have hY_le_T : Y ≤ T := hYle.trans ((Multiset.le_add_left Rout RH).trans
        (hRsplit ▸ (Multiset.le_add_left R (W.map H.subtype)).trans hR.symm.le))
      have hY_not_W : ∀ M : Multiset G, Y ≤ M → M ≠ W.map H.subtype := by
        intro M hYM hMW
        obtain ⟨y, hyY⟩ := Multiset.exists_mem_of_ne_zero hYne
        obtain ⟨yh, _, rfl⟩ := Multiset.mem_map.mp (hMW ▸ Multiset.mem_of_le hYM hyY)
        exact hRout_notMem _ (Multiset.mem_of_le hYle hyY) yh.2
      by_cases hY0 : Y.sum = 0
      · exact ⟨Y, hY_le_T, mem_minimalZeroSumSequences.mpr (isMinimalZeroSum_iff.mpr
          ⟨hYne, hY0, fun U hUY hUne hU0 ↦ hYmin U hUY hUne (hU0 ▸ H.zero_mem)⟩),
          hY_not_W Y le_rfl⟩
      · let yH : H := ⟨Y.sum, hYmem⟩
        have hyH_ne : -yH ≠ 0 := fun h ↦ hY0 (by simpa [yH] using congrArg Subtype.val h)
        have hneg_mem : -yH ∈ subseqSums W := by rw [hsums]; trivial
        obtain ⟨U₀, hU₀le, hU₀ne, hU₀sum⟩ := mem_subseqSums.mp hneg_mem
        have hexU : ∃ n : ℕ, ∃ U ≤ W, U ≠ 0 ∧ U.sum = -yH ∧ U.card = n :=
          ⟨U₀.card, U₀, hU₀le, hU₀ne, hU₀sum, rfl⟩
        obtain ⟨U_H, hUHle, hUHne, hUHsum, hUHcard⟩ := Nat.find_spec hexU
        have hUHmin : ∀ U' ≤ U_H, U' ≠ 0 → U'.sum = -yH → U' = U_H := fun U' h1 h2 h3 ↦
          Multiset.eq_of_le_of_card_le h1
            (hUHcard ▸ Nat.find_min' hexU ⟨U', h1.trans hUHle, h2, h3, rfl⟩)
        let U : Multiset G := U_H.map H.subtype + Y
        have hU_le_T : U ≤ T := by
          calc U
              = U_H.map H.subtype + Y := rfl
            _ ≤ W.map H.subtype + Rout := add_le_add (Multiset.map_le_map hUHle) hYle
            _ ≤ W.map H.subtype + (RH + Rout) :=
              add_le_add_right (Multiset.le_add_left Rout RH) _
            _ = T := by rw [hRsplit, ← hR]
        have hUne : U ≠ 0 := fun h0 ↦ hYne (add_eq_zero.mp h0).2
        have hUsum : U.sum = 0 := by
          simp only [U, Multiset.sum_add, ← map_multiset_sum, hUHsum]
          exact neg_add_cancel Y.sum
        have hUmin : IsMinimalZeroSum U := by
          refine isMinimalZeroSum_iff.mpr ⟨hUne, hUsum, fun V hVU hVne hVsum ↦ ?_⟩
          obtain ⟨V₁, hV₁le, V₂, hV₂le, rfl⟩ := exists_add_of_le_add hVU
          obtain ⟨U₁, hU₁le, rfl⟩ := exists_le_and_map_eq hV₁le
          have hVsum' : H.subtype U₁.sum + V₂.sum = 0 := by
            simpa [← map_multiset_sum] using hVsum
          have hV₂mem : V₂.sum ∈ H := by
            rw [eq_neg_of_add_eq_zero_right hVsum']
            exact H.neg_mem U₁.sum.2
          by_cases hV₂0 : V₂ = 0
          · subst hV₂0
            have hU₁ne : U₁ ≠ 0 := fun h0 ↦ hVne (by simp [h0])
            have hU₁sum : U₁.sum = 0 := Subtype.ext (by simpa using hVsum')
            have hU₁W : U₁ = W :=
              (mem_minimalZeroSumSequences.mp hW).eq_of_le (hU₁le.trans hUHle) hU₁ne hU₁sum
            have hUHW : U_H = W := le_antisymm hUHle (hU₁W ▸ hU₁le)
            rw [hUHW, (mem_minimalZeroSumSequences.mp hW).sum_eq_zero] at hUHsum
            exact (hyH_ne hUHsum.symm).elim
          · obtain rfl : V₂ = Y := hYmin V₂ hV₂le hV₂0 hV₂mem
            have hU₁sum : U₁.sum = -yH := Subtype.ext (eq_neg_of_add_eq_zero_left hVsum')
            have hU₁ne : U₁ ≠ 0 := fun h0 ↦ by
              rw [h0, Multiset.sum_zero] at hU₁sum; exact hyH_ne hU₁sum.symm
            rw [hUHmin U₁ hU₁le hU₁ne hU₁sum]
        exact ⟨U, hU_le_T, mem_minimalZeroSumSequences.mpr hUmin,
          hY_not_W U (Multiset.le_add_left Y (U_H.map H.subtype))⟩
  · obtain ⟨U, hUT, hUmin⟩ := exists_le_mem_of_universalZeroSumInvariant_le
      (universalZeroSumInvariant_minimalZeroSumSequences G).le hT
    exact ⟨U, hUT, hUmin, fun heq ↦ hWT (heq ▸ hUT)⟩

/-- Injective-homomorphism form of the generalized lifting lemma. -/
theorem universalZeroSumInvariant_sdiff_eq_davenportConstant_of_injective
    {K G : Type*} [AddCommGroup K] [AddCommGroup G] [Finite K] [Finite G]
    (f : K →+ G) (hf : Function.Injective f) {W : Multiset K}
    (hW : W ∈ minimalZeroSumSequences K) (hsums : subseqSums W = Set.univ)
    (hno : universalZeroSumInvariant K (minimalZeroSumSequences K \ {W}) =
      (davenportConstant K : ℕ∞)) :
    universalZeroSumInvariant G (minimalZeroSumSequences G \ {W.map f}) =
      (davenportConstant G : ℕ∞) := by
  let e : K ≃+ f.range :=
    AddEquiv.ofBijective f.rangeRestrict ⟨fun x y h ↦ hf (congrArg Subtype.val h),
      f.rangeRestrict_surjective⟩
  have hW' : W.map e ∈ minimalZeroSumSequences f.range := by
    rw [mem_minimalZeroSumSequences, isMinimalZeroSum_map_addEquiv_iff]
    exact mem_minimalZeroSumSequences.mp hW
  have hsums' : subseqSums (W.map e) = Set.univ := by
    change subseqSums (W.map e.toAddMonoidHom) = Set.univ
    rw [subseqSums_map, hsums, Set.image_univ]
    exact e.surjective.range_eq
  have hno' : universalZeroSumInvariant f.range
      (minimalZeroSumSequences f.range \ {W.map e}) = (davenportConstant f.range : ℕ∞) := by
    have himg : Multiset.map e '' (minimalZeroSumSequences K \ {W}) =
        minimalZeroSumSequences f.range \ {W.map e} := by
      rw [Set.image_sdiff (Multiset.map_injective e.injective),
        image_map_minimalZeroSumSequences, Set.image_singleton]
    rw [← himg, universalZeroSumInvariant_congr e, ← davenportConstant_congr e]
    exact hno
  have hmap : (W.map e).map f.range.subtype = W.map f := by
    rw [Multiset.map_map]
    rfl
  rw [← hmap]
  exact universalZeroSumInvariant_sdiff_eq_davenportConstant_of_subgroup f.range hW' hsums' hno'

/-- **Lemma 3.4**: if $H \le G$ is a subgroup of a finite abelian group
$G$ and $W \in \mathcal{A}(H)$ satisfies $|W| = \mathrm{D}(H) - 1$, $\Sigma(W) = H$, and no
sequence $x \cdot W$ ($x \in H$) isolates $W$, then
$\mathsf{d}_{\mathcal{A}(G) \setminus \{W\}}(G) = \mathrm{D}(G)$. -/
theorem universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one
    {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G) {W : Multiset H}
    (hW : W ∈ minimalZeroSumSequences H) (hcard : W.card = davenportConstant H - 1)
    (hsums : subseqSums W = Set.univ)
    (hnoniso : ∀ x : H, ∃ U ≤ x ::ₘ W, IsMinimalZeroSum U ∧ U ≠ W) :
    universalZeroSumInvariant G (minimalZeroSumSequences G \ {W.map H.subtype}) =
      (davenportConstant G : ℕ∞) :=
  universalZeroSumInvariant_sdiff_eq_davenportConstant_of_subgroup H hW hsums
    (universalZeroSumInvariant_sdiff_eq_davenportConstant_of_nonisolatable hcard hnoniso)

/-- Injective-homomorphism form of Lemma 3.4. -/
theorem universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one_injective
    {K G : Type*} [AddCommGroup K] [AddCommGroup G] [Finite K] [Finite G]
    (f : K →+ G) (hf : Function.Injective f) {W : Multiset K}
    (hW : W ∈ minimalZeroSumSequences K) (hcard : W.card = davenportConstant K - 1)
    (hsums : subseqSums W = Set.univ)
    (hnoniso : ∀ x : K, ∃ U ≤ x ::ₘ W, IsMinimalZeroSum U ∧ U ≠ W) :
    universalZeroSumInvariant G (minimalZeroSumSequences G \ {W.map f}) =
      (davenportConstant G : ℕ∞) :=
  universalZeroSumInvariant_sdiff_eq_davenportConstant_of_injective f hf hW hsums
    (universalZeroSumInvariant_sdiff_eq_davenportConstant_of_nonisolatable hcard hnoniso)

end LiftingLemmas

end Papers.arxiv_2607_02132
