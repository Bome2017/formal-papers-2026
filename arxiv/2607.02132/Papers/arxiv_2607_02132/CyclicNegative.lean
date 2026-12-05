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

public import Papers.arxiv_2607_02132.Lifting

/-!
# Non-Minimality of $\mathcal{A}(\mathbb{Z}/m\mathbb{Z})$ for $m \ge 6$

Constructs, for every integer $m \ge 6$, a minimal zero-sum sequence
$W \in \mathcal{A}(\mathbb{Z}/m\mathbb{Z})$ via the recursive halving decomposition of $m$ whose
nonempty subsequence sums cover $\mathbb{Z}/m\mathbb{Z}$ and whose removal preserves the Davenport
constant $\mathsf{d}_{\mathcal{A}(\mathbb{Z}/m\mathbb{Z}) \setminus \{W\}}(\mathbb{Z}/m\mathbb{Z})
= \mathrm{D}(\mathbb{Z}/m\mathbb{Z})$. This supplies the cyclic $\exp(G) \ge 6$ lifting input for
Theorem A of Guoqing Wang, *The universal zero-sum invariant and weighted zero-sum for infinite
abelian groups II* (`arXiv:2607.02132v1`).

All declarations live strictly inside `namespace Papers.arxiv_2607_02132` under standard Lean
axioms.

## Main declarations

* `exists_nonIsolatable_zmod_of_six_le`: existence of $W \in \mathcal{A}(\mathbb{Z}/m\mathbb{Z})$
  with $\Sigma(W) = \mathbb{Z}/m\mathbb{Z}$ and
  $\mathsf{d}_{\mathcal{A}(\mathbb{Z}/m\mathbb{Z}) \setminus \{W\}}(\mathbb{Z}/m\mathbb{Z}) =
  \mathrm{D}(\mathbb{Z}/m\mathbb{Z})$ for every $m \ge 6$.
* `not_isMinimalDavenportSet_zmod_of_six_le`: non-minimality of
  $\mathcal{A}(\mathbb{Z}/m\mathbb{Z})$ for every $m \ge 6$.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`, Section 1):
* Cyclic $\exp(G) \ge 6$ case of Theorem A — `exists_nonIsolatable_zmod_of_six_le`,
  `not_isMinimalDavenportSet_zmod_of_six_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup

section CyclicNegative

private def halvingList : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 =>
    let x := (n + 3) / 2
    x :: halvingList (n + 2 - x)
termination_by n => n
decreasing_by omega

private lemma halvingList_sum : ∀ r : ℕ, (halvingList r).sum = r
  | 0 => by simp [halvingList]
  | 1 => by simp [halvingList]
  | n + 2 => by rw [halvingList, List.sum_cons, halvingList_sum]; omega
termination_by r => r
decreasing_by omega

private lemma halvingList_pos : ∀ {r a : ℕ}, a ∈ halvingList r → 1 ≤ a
  | 0, a, ha => by simp [halvingList] at ha
  | 1, a, ha => by simp [halvingList] at ha; omega
  | n + 2, a, ha => by
    rw [halvingList, List.mem_cons] at ha
    rcases ha with rfl | ha'
    · omega
    · exact halvingList_pos ha'
termination_by r _ _ => r
decreasing_by omega

private lemma halvingList_le : ∀ {r a : ℕ}, 1 ≤ r → a ∈ halvingList r → a ≤ (r + 1) / 2
  | 0, _, hr, _ => by omega
  | 1, a, _, ha => by simp [halvingList] at ha; omega
  | n + 2, a, _, ha => by
    rw [halvingList, List.mem_cons] at ha
    rcases ha with rfl | ha'
    · omega
    · have h2 := halvingList_le (by omega : 1 ≤ n + 2 - (n + 3) / 2) ha'; omega
termination_by r _ _ _ => r
decreasing_by omega

private lemma one_mem_halvingList : ∀ {r : ℕ}, 1 ≤ r → 1 ∈ halvingList r
  | 0, hr => by omega
  | 1, _ => by simp [halvingList]
  | n + 2, _ => by rw [halvingList, List.mem_cons]; exact Or.inr (one_mem_halvingList (by omega))
termination_by r _ => r
decreasing_by omega

private lemma halvingList_subseqSums : ∀ {r k : ℕ}, 1 ≤ k → k ≤ r →
    ∃ U ≤ (halvingList r : Multiset ℕ), U ≠ 0 ∧ U.sum = k
  | 0, _, hk1, hkr => by omega
  | 1, k, hk1, hkr => by
    obtain rfl : k = 1 := by omega
    exact ⟨{1}, by simp [halvingList], Multiset.singleton_ne_zero 1, by simp⟩
  | n + 2, k, hk1, hkr => by
    let x := (n + 3) / 2
    let r' := n + 2 - x
    rcases lt_trichotomy k x with hkx | rfl | hxk
    · obtain ⟨U, hUle, hUne, hUsum⟩ := halvingList_subseqSums hk1 (by omega : k ≤ r')
      exact ⟨U, hUle.trans (by rw [halvingList]; exact Multiset.le_cons_self _ _), hUne, hUsum⟩
    · exact ⟨{x}, by rw [halvingList]; exact Multiset.singleton_le.mpr (by simp [x]),
        Multiset.singleton_ne_zero x, by simp⟩
    · obtain ⟨U', hU'le, _, hU'sum⟩ := halvingList_subseqSums (by omega) (by omega : k - x ≤ r')
      exact ⟨x ::ₘ U', by rw [halvingList]; exact Multiset.cons_le_cons x hU'le,
        Multiset.cons_ne_zero, by rw [Multiset.sum_cons, hU'sum]; omega⟩
termination_by r _ _ _ => r
decreasing_by all_goals omega

private lemma halvingList_length_le_half : ∀ {m : ℕ}, 6 ≤ m → (halvingList m).length ≤ m / 2
  | m, hm => by
    rcases (by omega : m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ 12 ≤ m) with
      rfl | rfl | rfl | rfl | rfl | rfl | hm12
    · simp [halvingList]
    · simp [halvingList]
    · simp [halvingList]
    · simp [halvingList]
    · simp [halvingList]
    · simp [halvingList]
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      have ih := halvingList_length_le_half (by omega : 6 ≤ n + 2 - (n + 3) / 2)
      rw [halvingList, List.length_cons]; omega
termination_by m _ => m
decreasing_by omega

private lemma halvingList_length_lt {q : ℕ} (hq : 3 ≤ q) : (halvingList q).length < q := by
  rcases (by omega : q = 3 ∨ q = 4 ∨ q = 5 ∨ 6 ≤ q) with rfl | rfl | rfl | hq6
  · simp [halvingList]
  · simp [halvingList]
  · simp [halvingList]
  · exact lt_of_le_of_lt (halvingList_length_le_half hq6) (by omega)

private lemma halvingList_length_ge_three {m : ℕ} (hm : 6 ≤ m) :
    3 ≤ (halvingList m).length := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [halvingList, List.length_cons]
  have hq : 3 ≤ n + 2 - (n + 3) / 2 := by omega
  have hsum := halvingList_sum (n + 2 - (n + 3) / 2)
  rcases hlist : halvingList (n + 2 - (n + 3) / 2) with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rw [hlist] at hsum; simp at hsum; omega
  · have ha := halvingList_le (by omega) (hlist ▸ List.mem_cons_self)
    rw [hlist, List.sum_singleton] at hsum; omega
  · simp

private lemma eq_of_isZeroSumFreeSeq_of_card_eq_sub_one
    {G : Type*} [AddCommGroup G] [Finite G] {T : Multiset G}
    (hfree : IsZeroSumFreeSeq T) (hcard : T.card = Nat.card G - 1)
    {x y : G} (hx : x ∈ T) (hy : y ∈ T) : x = y := by
  classical
  rw [isZeroSumFreeSeq_iff] at hfree
  by_contra hne
  have hy' : y ∈ T.erase x := (Multiset.mem_erase_of_ne (Ne.symm hne)).mpr hy
  let T' := (T.erase x).erase y
  have hTeq : T = x ::ₘ y ::ₘ T' := by rw [Multiset.cons_erase hy', Multiset.cons_erase hx]
  have hTcard : T'.card + 2 = T.card := by
    have h1 := congrArg Multiset.card hTeq; simp only [Multiset.card_cons] at h1; omega
  set k := T'.card
  obtain ⟨t, ht⟩ := exists_ofFn_eq_of_card_eq (n := k) rfl
  let pref : Fin (k + 1) → G :=
    fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1), t j
  let g : Fin (k + 2) → G := Fin.cases 0 fun i : Fin (k + 1) ↦ x + y + pref i
  have hpref_sub (a b : Fin (k + 1)) (hab : a < b) :
      pref b - pref a = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ a.1 ≤ j.1 ∧ j.1 < b.1), t j := by
    let A := Finset.univ.filter (fun j : Fin k ↦ j.1 < a.1)
    let S := Finset.univ.filter (fun j : Fin k ↦ a.1 ≤ j.1 ∧ j.1 < b.1)
    let B := Finset.univ.filter (fun j : Fin k ↦ j.1 < b.1)
    have hdisj : Disjoint A S := Finset.disjoint_left.mpr fun j hjA hjS ↦ by
      simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at hjA hjS; omega
    have hunion : A ∪ S = B := by
      ext j; simp only [A, S, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    change ∑ j ∈ B, t j - ∑ j ∈ A, t j = ∑ j ∈ S, t j
    rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  have hle_prefix (i : Fin (k + 1)) :
      (Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1)).val.map t ≤ T' :=
    (le_ofFn_iff.mpr ⟨_, rfl⟩).trans ht.le
  have hginj : Function.Injective g := by
    have hlt : ∀ a b : Fin (k + 2), a < b → g a ≠ g b := fun a b hab heq ↦ by
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact (lt_irrefl 0 hab).elim
        | succ j =>
          let F := Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1)
          have hUle : x ::ₘ y ::ₘ (F.val.map t) ≤ T := by
            rw [hTeq]; exact Multiset.cons_le_cons x (Multiset.cons_le_cons y (hle_prefix j))
          exact hfree _ hUle Multiset.cons_ne_zero
            (by simpa [pref, g, add_assoc] using heq.symm)
      | succ i =>
        induction b using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hab).elim
        | succ j =>
          have hij : i < j := Fin.succ_lt_succ_iff.mp hab
          let F := Finset.univ.filter (fun r : Fin k ↦ i.1 ≤ r.1 ∧ r.1 < j.1)
          have hFne : F.Nonempty := ⟨⟨i.1, by omega⟩, by simp [F]; omega⟩
          have hUle : F.val.map t ≤ T := by
            rw [hTeq]; refine le_trans ?_ (Multiset.le_cons_self _ _)
            refine le_trans ?_ (Multiset.le_cons_self _ _)
            exact (le_ofFn_iff.mpr ⟨F, rfl⟩).trans ht.le
          have h2 : pref j - pref i = 0 := sub_eq_zero.mpr (add_left_cancel heq).symm
          rw [hpref_sub i j hij] at h2
          exact hfree _ hUle (by simpa [Finset.val_eq_zero] using hFne.ne_empty) h2
    intro a b hab
    rcases lt_trichotomy a b with h1 | rfl | h2
    · exact (hlt a b h1 hab).elim
    · rfl
    · exact (hlt b a h2 hab.symm).elim
  have hx_not : x ∉ Finset.univ.image g := fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
    induction a using Fin.cases with
    | zero =>
      exact hfree {x} (Multiset.singleton_le.mpr hx) (Multiset.singleton_ne_zero x)
        (by simpa [g] using ha.symm)
    | succ i =>
      let F := Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1)
      have hUle : y ::ₘ (F.val.map t) ≤ T := by
        rw [hTeq]
        exact le_trans (Multiset.cons_le_cons y (hle_prefix i)) (Multiset.le_cons_self _ _)
      have h1 : x + (y + pref i) = x + 0 := by simpa [g, add_assoc] using ha
      exact hfree _ hUle Multiset.cons_ne_zero (by rw [Multiset.sum_cons]; exact add_left_cancel h1)
  have hy_not : y ∉ Finset.univ.image g := fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
    induction a using Fin.cases with
    | zero =>
      exact hfree {y} (Multiset.singleton_le.mpr hy) (Multiset.singleton_ne_zero y)
        (by simpa [g] using ha.symm)
    | succ i =>
      let F := Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1)
      have hUle : x ::ₘ (F.val.map t) ≤ T := by
        rw [hTeq, Multiset.cons_swap]
        exact le_trans (Multiset.cons_le_cons x (hle_prefix i)) (Multiset.le_cons_self _ _)
      have h1 : y + (x + pref i) = y + 0 := by simpa [g, add_left_comm, add_assoc] using ha
      exact hfree _ hUle Multiset.cons_ne_zero (by rw [Multiset.sum_cons]; exact add_left_cancel h1)
  let _instFinG : Fintype G := Fintype.ofFinite G
  have hcompl_card : (Finset.univ.image g)ᶜ.card ≤ 1 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hginj, Finset.card_fin,
      ← Nat.card_eq_fintype_card]
    omega
  exact hne (Finset.card_le_one.mp hcompl_card x (Finset.mem_compl.mpr hx_not)
    y (Finset.mem_compl.mpr hy_not))

private lemma map_natCast_sum {R : Type*} [AddCommMonoidWithOne R] (M : Multiset ℕ) :
    (M.map (Nat.cast : ℕ → R)).sum = (M.sum : R) := by
  simpa using (map_multiset_sum (Nat.castAddMonoidHom R) M).symm

private lemma multiset_le_of_sub_eq_zero {α : Type*} [DecidableEq α] {A B : Multiset α}
    (h : A - B = 0) : A ≤ B := by
  rw [Multiset.le_iff_count]
  intro a
  have hc := congrArg (Multiset.count a) h
  simp only [Multiset.count_sub, Multiset.count_zero] at hc
  omega

/-- For every $m \ge 6$, there exists a minimal zero-sum sequence
$W \in \mathcal{A}(\mathbb{Z}/m\mathbb{Z})$ whose nonempty subsequence sums equal all of
$\mathbb{Z}/m\mathbb{Z}$ and whose removal preserves
$\mathsf{d}_{\mathcal{A}(\mathbb{Z}/m\mathbb{Z}) \setminus \{W\}}(\mathbb{Z}/m\mathbb{Z}) =
\mathrm{D}(\mathbb{Z}/m\mathbb{Z})$. -/
theorem exists_nonIsolatable_zmod_of_six_le {m : ℕ} (hm : 6 ≤ m) :
    ∃ W : Multiset (ZMod m),
      W ∈ minimalZeroSumSequences (ZMod m) ∧
      subseqSums W = Set.univ ∧
      universalZeroSumInvariant (ZMod m) (minimalZeroSumSequences (ZMod m) \ {W}) =
        (davenportConstant (ZMod m) : ℕ∞) := by
  classical
  have : NeZero m := ⟨by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have : Fact (1 < n + 2) := ⟨by omega⟩
  set x₀ : ℕ := (n + 3) / 2
  set q : ℕ := n + 2 - x₀
  have hq3 : 3 ≤ q := by omega
  have hx₀3 : 3 ≤ x₀ := by omega
  have hxq_eq : x₀ + q = n + 2 := by omega
  let Wnat : Multiset ℕ := (halvingList (n + 2) : Multiset ℕ)
  let WtailNat : Multiset ℕ := (halvingList q : Multiset ℕ)
  let W : Multiset (ZMod (n + 2)) := Wnat.map Nat.cast
  let Wtail : Multiset (ZMod (n + 2)) := WtailNat.map Nat.cast
  have hW_split : W = (x₀ : ZMod (n + 2)) ::ₘ Wtail := by
    simp only [W, Wnat, Wtail, WtailNat, halvingList]; rfl
  have hW_mem : W ∈ minimalZeroSumSequences (ZMod (n + 2)) := by
    rw [mem_minimalZeroSumSequences, isMinimalZeroSum_iff]
    refine ⟨by rw [hW_split]; exact Multiset.cons_ne_zero, ?_, fun U hU hUne hUsum ↦ ?_⟩
    · have hs : Wnat.sum = n + 2 := by simpa [Wnat] using halvingList_sum (n + 2)
      rw [map_natCast_sum, hs, ZMod.natCast_self]
    · obtain ⟨U₀, hU₀le, rfl⟩ := exists_le_and_map_eq hU
      have hU₀ne : U₀ ≠ 0 := fun h0 ↦ hUne (by simp [h0])
      have hU₀pos : 1 ≤ U₀.sum := by
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hU₀ne
        exact (halvingList_pos (Multiset.mem_coe.mp (Multiset.mem_of_le hU₀le ha))).trans
          (Multiset.le_sum_of_mem ha)
      have hU₀le_sum : U₀.sum ≤ n + 2 := by
        have hdiff := Multiset.sub_add_cancel hU₀le
        have hsum_le : U₀.sum ≤ Wnat.sum := by
          rw [← hdiff, Multiset.sum_add]; exact Nat.le_add_left _ _
        simpa [Wnat, halvingList_sum (n + 2)] using hsum_le
      rw [map_natCast_sum] at hUsum
      have hdvd : n + 2 ∣ U₀.sum := (ZMod.natCast_eq_zero_iff U₀.sum (n + 2)).mp hUsum
      have hU₀eq_sum : U₀.sum = n + 2 := le_antisymm hU₀le_sum (Nat.le_of_dvd hU₀pos hdvd)
      have hrem_sum : (Wnat - U₀).sum = 0 := by
        have h1 : (Wnat - U₀).sum + U₀.sum = Wnat.sum := by
          rw [← Multiset.sum_add, Multiset.sub_add_cancel hU₀le]
        have h2 : Wnat.sum = n + 2 := by simpa [Wnat] using halvingList_sum (n + 2)
        omega
      have hrem0 : Wnat - U₀ = 0 := by
        by_contra hne
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have ha1 : 1 ≤ a := halvingList_pos
          (Multiset.mem_coe.mp (Multiset.mem_of_le (Multiset.sub_le_self Wnat U₀) ha))
        have hle := ha1.trans (Multiset.le_sum_of_mem ha)
        omega
      rw [le_antisymm hU₀le (multiset_le_of_sub_eq_zero hrem0)]
  have hW_sums : subseqSums W = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro z
    by_cases hz : z = 0
    · subst hz
      exact mem_subseqSums.mpr ⟨W, le_rfl, (mem_minimalZeroSumSequences.mp hW_mem).ne_zero,
        (mem_minimalZeroSumSequences.mp hW_mem).sum_eq_zero⟩
    · have hz_pos : 1 ≤ z.val := Nat.pos_of_ne_zero fun h0 ↦ hz (by
        rw [← ZMod.natCast_zmod_val z, h0, Nat.cast_zero])
      obtain ⟨U₀, hU₀le, hU₀ne, hU₀sum⟩ := halvingList_subseqSums hz_pos (ZMod.val_lt z).le
      refine mem_subseqSums.mpr ⟨U₀.map Nat.cast, Multiset.map_le_map hU₀le,
        by simpa using hU₀ne, ?_⟩
      rw [map_natCast_sum, hU₀sum, ZMod.natCast_zmod_val]
  have hx₀_not_Wtail : (x₀ : ZMod (n + 2)) ∉ Wtail := by
    intro hmem
    obtain ⟨a, ha, haeq⟩ := Multiset.mem_map.mp hmem
    have ha_le : a ≤ (q + 1) / 2 := halvingList_le (by omega) (Multiset.mem_coe.mp ha)
    have hval := congrArg ZMod.val haeq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have h1_mem_Wtail : (1 : ZMod (n + 2)) ∈ Wtail :=
    Multiset.mem_map.mpr ⟨1, Multiset.mem_coe.mpr (one_mem_halvingList (by omega)), by simp⟩
  have hx1_ne : (x₀ : ZMod (n + 2)) ≠ 1 := by
    intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_one (n + 2)] at hval
    omega
  refine ⟨W, hW_mem, hW_sums, ?_⟩
  have hge : (davenportConstant (ZMod (n + 2)) : ℕ∞) ≤
      universalZeroSumInvariant (ZMod (n + 2)) (minimalZeroSumSequences (ZMod (n + 2)) \ {W}) := by
    rw [← universalZeroSumInvariant_minimalZeroSumSequences (ZMod (n + 2))]
    exact universalZeroSumInvariant_anti Set.sdiff_subset
  refine le_antisymm ?_ hge
  rw [universalZeroSumInvariant_le_natCast_iff (davenportConstant_pos (ZMod (n + 2)))]
  intro S hS
  have hSm : S.card = n + 2 := by simpa [davenportConstant_zmod] using hS
  by_cases hWS : W ≤ S
  · obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hWS
    have hWcard_le : W.card ≤ (n + 2) / 2 := by
      simpa [W, Wnat] using halvingList_length_le_half hm
    have hWcard_ge : 3 ≤ W.card := by
      simpa [W, Wnat] using halvingList_length_ge_three hm
    have hRcard : x₀ ≤ R.card := by
      have h1 := congrArg Multiset.card hR; rw [hSm, Multiset.card_add] at h1; omega
    by_cases hex_out : ∃ y ∈ R, y ∉ W
    · obtain ⟨y, hyR, hyW⟩ := hex_out
      obtain ⟨U, hUle, hUmin, hUne⟩ := exists_minimalZeroSum_cons_ne_of_notMem hW_mem hW_sums hyW
      have hcon : y ::ₘ W ≤ S := by
        rw [hR, ← Multiset.singleton_add, add_comm W R]
        exact add_le_add (Multiset.singleton_le.mpr hyR) le_rfl
      exact ⟨U, hUle.trans hcon, mem_minimalZeroSumSequences.mpr hUmin, hUne⟩
    · push Not at hex_out
      by_cases hx₀R : (x₀ : ZMod (n + 2)) ∈ R
      · obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem hx₀R
        by_cases heven : (n + 2) % 2 = 0
        · let U : Multiset (ZMod (n + 2)) :=
            (x₀ : ZMod (n + 2)) ::ₘ {(x₀ : ZMod (n + 2))}
          have hUle : U ≤ S := by
            rw [hR, hW_split, Multiset.cons_add, Multiset.add_cons]
            exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
          have hUsum : U.sum = 0 := by
            have hsum_nat : x₀ + x₀ = n + 2 := by omega
            have h1 : (x₀ : ZMod (n + 2)) + (x₀ : ZMod (n + 2)) =
                ((x₀ + x₀ : ℕ) : ZMod (n + 2)) := by
              simp [Nat.cast_add]
            simp [U, h1, hsum_nat]
          have hx₀0 : (x₀ : ZMod (n + 2)) ≠ 0 := by
            intro h0
            have hval := congrArg ZMod.val h0
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval; omega
          have hUmin : IsMinimalZeroSum U := by
            refine isMinimalZeroSum_iff.mpr ⟨by simp [U], hUsum, fun V hVU hVne hVsum ↦ ?_⟩
            by_cases hVcard : V.card = 1
            · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hVcard
              have ha0 : a = 0 := by simpa using hVsum
              have ha := Multiset.mem_of_le hVU (Multiset.mem_singleton_self a)
              rw [ha0] at ha
              simp [U, hx₀0.symm] at ha
            · have hUcard : U.card = 2 := by simp [U]
              have hVle2 : V.card ≤ 2 := (Multiset.card_le_card hVU).trans_eq hUcard
              have hVpos : 1 ≤ V.card := Multiset.card_pos.mpr hVne
              exact Multiset.eq_of_le_of_card_le hVU (by omega)
          refine ⟨U, hUle, mem_minimalZeroSumSequences.mpr hUmin, fun heq ↦ ?_⟩
          have hc := congrArg Multiset.card heq
          have hUc : U.card = 2 := by simp [U]
          omega
        · have hodd : n + 2 = 2 * q + 1 := by omega
          have hx₀q : x₀ = q + 1 := by omega
          have hR'card : q ≤ R'.card := by simp only [Multiset.card_cons] at hRcard; omega
          have h2x₀ : (x₀ : ZMod (n + 2)) + (x₀ : ZMod (n + 2)) = 1 := by
            have hnat : x₀ + x₀ = (n + 2) + 1 := by omega
            calc (x₀ : ZMod (n + 2)) + (x₀ : ZMod (n + 2))
                = ((x₀ + x₀ : ℕ) : ZMod (n + 2)) := by push_cast; rfl
              _ = ((n + 2 + 1 : ℕ) : ZMod (n + 2)) := by rw [hnat]
              _ = 1 := by simp
          by_cases hx₀R' : (x₀ : ZMod (n + 2)) ∈ R'
          · obtain ⟨R'', rfl⟩ := Multiset.exists_cons_of_mem hx₀R'
            obtain ⟨Wtail', hWtail'⟩ := Multiset.exists_cons_of_mem h1_mem_Wtail
            let U₀ : Multiset (ZMod (n + 2)) :=
              (x₀ : ZMod (n + 2)) ::ₘ (x₀ : ZMod (n + 2)) ::ₘ (x₀ : ZMod (n + 2)) ::ₘ Wtail'
            have hU₀le : U₀ ≤ S := by
              rw [hR, hW_split, hWtail', Multiset.cons_add, Multiset.cons_add,
                Multiset.add_cons, Multiset.add_cons]
              refine Multiset.cons_le_cons _ (le_trans ?_ (Multiset.le_cons_self _ _))
              exact Multiset.cons_le_cons _
                (Multiset.cons_le_cons _ (Multiset.le_add_right _ _))
            have hU₀sum : U₀.sum = 0 := by
              have hWsum : W.sum = 0 := (mem_minimalZeroSumSequences.mp hW_mem).sum_eq_zero
              rw [hW_split, hWtail', Multiset.sum_cons, Multiset.sum_cons] at hWsum
              simp only [U₀, Multiset.sum_cons]
              calc (x₀ : ZMod (n + 2)) + ((x₀ : ZMod (n + 2)) + ((x₀ : ZMod (n + 2)) + Wtail'.sum))
                  = ((x₀ : ZMod (n + 2)) + (x₀ : ZMod (n + 2))) +
                      ((x₀ : ZMod (n + 2)) + Wtail'.sum) := by ac_rfl
                _ = (x₀ : ZMod (n + 2)) + (1 + Wtail'.sum) := by rw [h2x₀]; ac_rfl
                _ = 0 := hWsum
            obtain ⟨U, hUU₀, hUmin⟩ := exists_minimalZeroSum_le Multiset.cons_ne_zero hU₀sum
            refine ⟨U, hUU₀.trans hU₀le, mem_minimalZeroSumSequences.mpr hUmin, fun hUW ↦ ?_⟩
            have hcnt1 : U₀.count (1 : ZMod (n + 2)) = Wtail'.count 1 := by
              simp [U₀, hx1_ne.symm]
            have hcntW : W.count (1 : ZMod (n + 2)) = Wtail'.count 1 + 1 := by
              rw [hW_split, hWtail']
              simp [hx1_ne.symm]
            have hWU₀ : W ≤ U₀ := hUW ▸ hUU₀
            have hle_cnt : W.count 1 ≤ U₀.count 1 := (Multiset.le_iff_count.mp hWU₀) 1
            omega
          · have hR'tail : ∀ y ∈ R', y ∈ Wtail := fun y hyR' ↦ by
              have hyW := hex_out y (Multiset.mem_cons_of_mem hyR')
              rw [hW_split, Multiset.mem_cons] at hyW
              exact hyW.resolve_left fun heq ↦ hx₀R' (heq ▸ hyR')
            have hR'nat_ex : ∀ y : {z : ZMod (n + 2) // z ∈ R'},
                ∃ a : ℕ, a ∈ halvingList q ∧ (a : ZMod (n + 2)) = y.1 := fun y ↦ by
              obtain ⟨a, ha, haeq⟩ := Multiset.mem_map.mp (hR'tail y.1 y.2)
              exact ⟨a, Multiset.mem_coe.mp ha, haeq⟩
            let R'nat : Multiset ℕ :=
              R'.attach.map fun y ↦ Classical.choose (hR'nat_ex y)
            have hR'nat_card : R'nat.card = R'.card := by simp [R'nat]
            have hR'nat_map : R'nat.map (Nat.cast : ℕ → ZMod (n + 2)) = R' := by
              dsimp only [R'nat]; rw [Multiset.map_map]
              conv_rhs => rw [← Multiset.attach_map_val R']
              exact congrArg (Multiset.map · R'.attach)
                (funext fun y ↦ (Classical.choose_spec (hR'nat_ex y)).2)
            have hR'nat_mem : ∀ a ∈ R'nat, a ∈ halvingList q := fun a ha ↦ by
              obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp ha
              exact (Classical.choose_spec (hR'nat_ex y)).1
            obtain ⟨r, hr⟩ := exists_ofFn_eq_of_card_eq hR'nat_card
            have hr_pos : ∀ i : Fin R'.card, 1 ≤ r i := fun i ↦
              halvingList_pos (hR'nat_mem _ (hr ▸ mem_ofFn.mpr ⟨i, rfl⟩))
            have hr_le : ∀ i : Fin R'.card, r i ≤ q := fun i ↦ by
              have h1 := halvingList_le (by omega : 1 ≤ q)
                (hR'nat_mem _ (hr ▸ mem_ofFn.mpr ⟨i, rfl⟩))
              omega
            let pref : ℕ → ℕ :=
              fun j ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin R'.card ↦ i.1 < j), r i
            have hfilt_univ :
                Finset.univ.filter (fun i : Fin R'.card ↦ i.1 < R'.card) = Finset.univ := by
              ext i; simp
            have hex_j : ∃ j : ℕ, q ≤ pref j := by
              refine ⟨R'.card, ?_⟩
              have hsum_ge : R'.card ≤ ∑ i : Fin R'.card, r i := by
                calc R'.card = ∑ _ : Fin R'.card, 1 := by simp
                  _ ≤ ∑ i : Fin R'.card, r i := Finset.sum_le_sum fun i _ ↦ hr_pos i
              simpa [pref, hfilt_univ] using hR'card.trans hsum_ge
            let j := Nat.find hex_j
            have hj_spec : q ≤ pref j := Nat.find_spec hex_j
            have hj0 : 0 < j := by
              by_contra h0
              have hje : j = 0 := by omega
              have hp0 : pref 0 = 0 := by simp [pref]
              rw [hje, hp0] at hj_spec; omega
            have hj_le : j ≤ R'.card := Nat.find_min' hex_j (by
              have hsum_ge : R'.card ≤ ∑ i : Fin R'.card, r i := by
                calc R'.card = ∑ _ : Fin R'.card, 1 := by simp
                  _ ≤ ∑ i : Fin R'.card, r i := Finset.sum_le_sum fun i _ ↦ hr_pos i
              simpa [pref, hfilt_univ] using hR'card.trans hsum_ge)
            have hj_prev : pref (j - 1) < q :=
              Nat.lt_of_not_ge (Nat.find_min hex_j (by omega))
            let j0 : Fin R'.card := ⟨j - 1, by omega⟩
            have hpref_step : pref j = pref (j - 1) + r j0 := by
              have hfilt : Finset.univ.filter (fun i : Fin R'.card ↦ i.1 < j) =
                  insert j0 (Finset.univ.filter (fun i : Fin R'.card ↦ i.1 < j - 1)) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff, j0]; omega
              have hnot : j0 ∉ Finset.univ.filter (fun i : Fin R'.card ↦ i.1 < j - 1) := by
                simp [j0]
              simp only [pref, hfilt, Finset.sum_insert hnot]; omega
            have hpref_lt : pref j < n + 2 := by have := hr_le j0; omega
            let F := Finset.univ.filter (fun i : Fin R'.card ↦ i.1 < j)
            have hFne : F.Nonempty := ⟨⟨0, by omega⟩, by simp [F, hj0]⟩
            let Ynat : Multiset ℕ := F.val.map r
            have hYnat_le : Ynat ≤ R'nat := by
              rw [← hr, le_ofFn_iff]; exact ⟨F, rfl⟩
            let Y : Multiset (ZMod (n + 2)) := Ynat.map Nat.cast
            have hYle : Y ≤ R' := by rw [← hR'nat_map]; exact Multiset.map_le_map hYnat_le
            have hYne : Y ≠ 0 := by simpa [Y, Ynat, Finset.val_eq_zero] using hFne.ne_empty
            have hYsum : Y.sum = (pref j : ZMod (n + 2)) := by
              rw [map_natCast_sum]; rfl
            by_cases hpq : pref j = q
            · let U₀ : Multiset (ZMod (n + 2)) := (x₀ : ZMod (n + 2)) ::ₘ Y
              have hU₀le : U₀ ≤ S := by
                rw [hR]
                exact le_trans (Multiset.cons_le_cons _ hYle) (Multiset.le_add_left _ W)
              have hU₀sum : U₀.sum = 0 := by
                simp only [U₀, Multiset.sum_cons, hYsum, hpq]
                have hcast : (x₀ : ZMod (n + 2)) + (q : ZMod (n + 2)) =
                    ((x₀ + q : ℕ) : ZMod (n + 2)) := by
                  push_cast; rfl
                rw [hcast, hxq_eq, ZMod.natCast_self]
              by_cases hWU₀ : W ≤ U₀
              · have hWtail_le_R' : Wtail ≤ R' := by
                  rw [hW_split] at hWU₀
                  exact ((Multiset.cons_le_cons_iff _).mp hWU₀).trans hYle
                have hdiff_ne : R' - Wtail ≠ 0 := by
                  intro h0
                  have hle := multiset_le_of_sub_eq_zero h0
                  have hc := Multiset.card_le_card hle
                  have hlt := halvingList_length_lt hq3
                  have hWc : Wtail.card = (halvingList q).length := by simp [Wtail, WtailNat]
                  omega
                obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hdiff_ne
                have hzR' : z ∈ R' := Multiset.mem_of_le (Multiset.sub_le_self R' Wtail) hz
                obtain ⟨a, ha, haeq⟩ := Multiset.mem_map.mp (hR'tail z hzR')
                have ha1 : 1 ≤ a := halvingList_pos (Multiset.mem_coe.mp ha)
                have haq : a ≤ q :=
                  (halvingList_le (by omega) (Multiset.mem_coe.mp ha)).trans (by omega)
                have hk_pos : 1 ≤ (n + 2) - a := by omega
                have hk_le : (n + 2) - a ≤ 2 * q := by omega
                have hexV : ∃ V₀ ≤ WtailNat + WtailNat, V₀ ≠ 0 ∧ V₀.sum = (n + 2) - a := by
                  rcases le_or_gt ((n + 2) - a) q with hle | hgt
                  · obtain ⟨V₀, hV₀le, hV₀ne, hV₀sum⟩ := halvingList_subseqSums hk_pos hle
                    exact ⟨V₀, hV₀le.trans (Multiset.le_add_right _ _), hV₀ne, hV₀sum⟩
                  · obtain ⟨V₁, hV₁le, _, hV₁sum⟩ :=
                      halvingList_subseqSums (by omega) (by omega : (n + 2) - a - q ≤ q)
                    refine ⟨WtailNat + V₁, add_le_add le_rfl hV₁le, fun h0 ↦ ?_, ?_⟩
                    · have := congrArg Multiset.sum (add_eq_zero.mp h0).1
                      have hsumq : WtailNat.sum = q := by simpa [WtailNat] using halvingList_sum q
                      rw [hsumq, Multiset.sum_zero] at this; omega
                    · rw [Multiset.sum_add, show WtailNat.sum = q by
                        simpa [WtailNat] using halvingList_sum q, hV₁sum]; omega
                obtain ⟨V₀, hV₀le, hV₀ne, hV₀sum⟩ := hexV
                let V := V₀.map (Nat.cast : ℕ → ZMod (n + 2))
                have hVle : V ≤ Wtail + Wtail := by
                  simpa [V, Wtail, Multiset.map_add] using Multiset.map_le_map hV₀le
                have hzV_le : z ::ₘ V ≤ S := by
                  rw [hR, hW_split, Multiset.cons_add, Multiset.add_cons]
                  refine le_trans ?_ (Multiset.le_cons_self _ _)
                  have hzRW : z ::ₘ Wtail ≤ R' := by
                    rw [← Multiset.singleton_add, ← Multiset.sub_add_cancel hWtail_le_R']
                    exact add_le_add (Multiset.singleton_le.mpr hz) le_rfl
                  calc z ::ₘ V
                      ≤ z ::ₘ (Wtail + Wtail) := Multiset.cons_le_cons z hVle
                    _ = Wtail + (z ::ₘ Wtail) := by
                        simp only [← Multiset.singleton_add]; ac_rfl
                    _ ≤ Wtail + R' := add_le_add le_rfl hzRW
                    _ ≤ (x₀ : ZMod (n + 2)) ::ₘ (Wtail + R') := Multiset.le_cons_self _ _
                have hzV_sum : (z ::ₘ V).sum = 0 := by
                  rw [Multiset.sum_cons, ← haeq]
                  have hVs : V.sum = (((n + 2) - a : ℕ) : ZMod (n + 2)) := by
                    rw [map_natCast_sum, hV₀sum]
                  rw [hVs, ← Nat.cast_add, Nat.add_sub_of_le (by omega : a ≤ n + 2),
                    ZMod.natCast_self]
                have hx₀_not_zV : (x₀ : ZMod (n + 2)) ∉ z ::ₘ V := by
                  rw [Multiset.mem_cons]; push Not
                  refine ⟨fun heq ↦ hx₀R' (heq ▸ hzR'), fun hmem ↦ ?_⟩
                  have hm := Multiset.mem_of_le hVle hmem
                  rw [Multiset.mem_add] at hm
                  rcases hm with h | h <;> exact hx₀_not_Wtail h
                obtain ⟨U, hUzV, hUmin⟩ := exists_minimalZeroSum_le Multiset.cons_ne_zero hzV_sum
                refine ⟨U, hUzV.trans hzV_le, mem_minimalZeroSumSequences.mpr hUmin, fun hUW ↦ ?_⟩
                exact hx₀_not_zV
                  (Multiset.mem_of_le hUzV (hUW ▸ hW_split ▸ Multiset.mem_cons_self _ _))
              · obtain ⟨U, hUU₀, hUmin⟩ :=
                  exists_minimalZeroSum_le Multiset.cons_ne_zero hU₀sum
                exact ⟨U, hUU₀.trans hU₀le, mem_minimalZeroSumSequences.mpr hUmin,
                  fun hUW ↦ hWU₀ (hUW ▸ hUU₀)⟩
            · have hrem_pos : 1 ≤ (n + 2) - pref j := by omega
              have hrem_le : (n + 2) - pref j ≤ q := by omega
              obtain ⟨V₀, hV₀le, hV₀ne, hV₀sum⟩ := halvingList_subseqSums hrem_pos hrem_le
              let V := V₀.map (Nat.cast : ℕ → ZMod (n + 2))
              have hVle : V ≤ Wtail := Multiset.map_le_map hV₀le
              have hVYle : V + Y ≤ S := by
                rw [hR, hW_split, Multiset.cons_add, Multiset.add_cons]
                exact le_trans (add_le_add hVle hYle)
                  (le_trans (Multiset.le_cons_self _ _) (Multiset.le_cons_self _ _))
              have hVYne : V + Y ≠ 0 := fun h0 ↦ hYne (add_eq_zero.mp h0).2
              have hVYsum : (V + Y).sum = 0 := by
                have hVs : V.sum = (((n + 2) - pref j : ℕ) : ZMod (n + 2)) := by
                  rw [map_natCast_sum, hV₀sum]
                rw [Multiset.sum_add, hVs, hYsum, ← Nat.cast_add,
                  Nat.sub_add_cancel hpref_lt.le, ZMod.natCast_self]
              have hx₀_not_VY : (x₀ : ZMod (n + 2)) ∉ V + Y := by
                rw [Multiset.mem_add]; push Not
                exact ⟨fun hm ↦ hx₀_not_Wtail (Multiset.mem_of_le hVle hm),
                  fun hm ↦ hx₀R' (Multiset.mem_of_le hYle hm)⟩
              obtain ⟨U, hUVY, hUmin⟩ := exists_minimalZeroSum_le hVYne hVYsum
              exact ⟨U, hUVY.trans hVYle, mem_minimalZeroSumSequences.mpr hUmin, fun hUW ↦
                hx₀_not_VY (Multiset.mem_of_le hUVY (hUW ▸ hW_split ▸ Multiset.mem_cons_self _ _))⟩
      · let T₁ : Multiset (ZMod (n + 2)) := Wtail + R
        have hT₁le : T₁ ≤ S := by
          rw [hR, hW_split, Multiset.cons_add]; exact Multiset.le_cons_self _ _
        have hT₁card : T₁.card = Nat.card (ZMod (n + 2)) - 1 := by
          have hc := congrArg Multiset.card hR
          rw [hW_split, Multiset.cons_add, Multiset.card_cons, hSm] at hc
          dsimp only [T₁]; rw [Nat.card_zmod]; omega
        have hhead_mem : (((q + 1) / 2 : ℕ) : ZMod (n + 2)) ∈ Wtail := by
          obtain ⟨q₀, hq₀⟩ : ∃ q₀, q = q₀ + 2 := ⟨q - 2, by omega⟩
          have hmem : (q + 1) / 2 ∈ halvingList q := by
            rw [hq₀, halvingList]; simp [show (q₀ + 3) / 2 = (q₀ + 2 + 1) / 2 by omega]
          exact Multiset.mem_map.mpr ⟨_, Multiset.mem_coe.mpr hmem, rfl⟩
        have hhead_ne_one : (((q + 1) / 2 : ℕ) : ZMod (n + 2)) ≠ 1 := by
          intro heq
          have hval := congrArg ZMod.val heq
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_one (n + 2)] at hval
          omega
        have hnot_free : ¬ IsZeroSumFreeSeq T₁ := fun hfree ↦ hhead_ne_one
          (eq_of_isZeroSumFreeSeq_of_card_eq_sub_one hfree hT₁card
            (Multiset.mem_add.mpr (Or.inl hhead_mem))
            (Multiset.mem_add.mpr (Or.inl h1_mem_Wtail)))
        obtain ⟨U, hUT₁, hUmin⟩ := not_isZeroSumFreeSeq_iff_exists_minimalZeroSum.mp hnot_free
        have hx₀_not_T₁ : (x₀ : ZMod (n + 2)) ∉ T₁ := by
          rw [Multiset.mem_add]; push Not; exact ⟨hx₀_not_Wtail, hx₀R⟩
        exact ⟨U, hUT₁.trans hT₁le, mem_minimalZeroSumSequences.mpr hUmin, fun hUW ↦
          hx₀_not_T₁ (Multiset.mem_of_le hUT₁ (hUW ▸ hW_split ▸ Multiset.mem_cons_self _ _))⟩
  · obtain ⟨U, hUS, hUmin⟩ := exists_le_mem_of_universalZeroSumInvariant_le
      (universalZeroSumInvariant_minimalZeroSumSequences (ZMod (n + 2))).le hS
    exact ⟨U, hUS, hUmin, fun heq ↦ hWS (heq ▸ hUS)⟩

/-- For every $m \ge 6$, $\mathcal{A}(\mathbb{Z}/m\mathbb{Z})$ is not minimal with respect to
$\mathrm{D}(\mathbb{Z}/m\mathbb{Z}) = m$. -/
theorem not_isMinimalDavenportSet_zmod_of_six_le :
    ∀ m : ℕ, 6 ≤ m → ¬ IsMinimalDavenportSet (ZMod m) (minimalZeroSumSequences (ZMod m)) := by
  intro m hm hmin
  have : NeZero m := ⟨by omega⟩
  obtain ⟨W, hW, _, hno⟩ := exists_nonIsolatable_zmod_of_six_le hm
  exact ((isMinimalDavenportSet_minimalZeroSumSequences_iff_forall_diff_singleton (ZMod m)).mp
    hmin W hW) hno

end CyclicNegative

end Papers.arxiv_2607_02132
