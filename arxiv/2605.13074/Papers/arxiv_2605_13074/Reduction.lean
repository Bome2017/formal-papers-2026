module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.Ultrabubbles
public import Papers.arxiv_2605_13074.WeakSuperbubbles

/-!
# Reduction from Ultrabubbles to Weak Superbubbles in the Double Covering Graph

Formalization of Theorem `thm:equivalence` (`main.tex:695-699,796-858`) and the filtering and
translation bijection used in the final theorem (`main.tex:709-719`) of `arXiv:2605.13074`.

## Main results

* `Papers.«arxiv-2605.13074».double_isWeakSuperbubbleSimplified_iff_flip`: skew-symmetry of weak
  superbubbles in the double covering graph `G.double`.
* `Papers.«arxiv-2605.13074».double_weakSuperbubble_disjoint_flip`: key disjointness lemma — for
  any minimal weak superbubble `(ua, vb.flip)` in `G.double` with `ua.1 ≠ vb.1`, its weak
  superbubble component contains at most one sign of each node (`V(B') ∩ V(C') = ∅`).
* `Papers.«arxiv-2605.13074».isUltrabubbleSimplified_iff_double_weakSuperbubble`
  (`thm:equivalence`, `main.tex:695-699`): `{ua, vb}` is an ultrabubble in `G` iff `ua.1 ≠ vb.1`
  and both `(ua, vb.flip)` and `(vb, ua.flip)` are weak superbubbles in `G.double`.
* `Papers.«arxiv-2605.13074».isUltrabubbleComplex_iff_double_weakSuperbubbleOriginal`:
  `thm:equivalence` directly in terms of the original Paten–Sena (`def:ultrabubble-complex`) and
  Gärtner et al. (`def:superbubble-original`) definitions on finite graphs.
* `Papers.«arxiv-2605.13074».ultrabubble_mem_iff_exists_filtered_weakSuperbubble`: filtering
  weak superbubbles `(x, y)` of `G.double` on `Fin n` by `x.1 < y.1` and mapping
  `(x, y) ↦ s(x, y.flip)` bijects with the set of all ultrabubbles of `G`.
-/

public section

namespace Papers.arxiv_2605_13074

open BidirectedGraph

section SkewSymmetry

variable {V : Type*}

/-- Flip-reversing a simple directed path in `G.double` yields a simple directed path between the
flipped endpoints. -/
theorem isDipath_double_flipReverse {G : BidirectedGraph V} {s t : SignedNode V}
    {p : List (SignedNode V)} (hp : G.double.IsDipath s t p) :
    G.double.IsDipath t.flip s.flip (flipReverse p) := by
  have hw : G.IsWalk t.flip s.flip (flipReverse p) := isWalk_flipReverse hp.2
  have hnd : (flipReverse p).Nodup := by
    rw [flipReverse, List.nodup_reverse]
    exact hp.1.map fun x y h => by
      have := congrArg SignedNode.flip h
      simpa using this
  exact isDipath_iff_nodup_isDiwalk.mpr ⟨hnd, hw⟩

theorem isDipath_double_flipReverse_iff {G : BidirectedGraph V} {s t : SignedNode V}
    {p : List (SignedNode V)} :
    G.double.IsDipath t.flip s.flip (flipReverse p) ↔ G.double.IsDipath s t p :=
  ⟨fun h => by simpa using isDipath_double_flipReverse h, isDipath_double_flipReverse⟩

/-- Skew-symmetry of `weakSuperbubbleComponent` in `G.double`. -/
theorem weakSuperbubbleComponent_double_flip (G : BidirectedGraph V) (ua vb : SignedNode V) :
    (∀ x, x ∈ (weakSuperbubbleComponent G.double ua vb.flip).verts ↔
      x.flip ∈ (weakSuperbubbleComponent G.double vb ua.flip).verts) ∧
    (∀ x y, (weakSuperbubbleComponent G.double ua vb.flip).Adj x y ↔
      (weakSuperbubbleComponent G.double vb ua.flip).Adj y.flip x.flip) := by
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · simp only [weakSuperbubbleComponent_verts, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | ⟨p, hp, hxp⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (SignedNode.flip_flip vb)
      · exact Or.inr (Or.inr ⟨flipReverse p, by simpa using isDipath_double_flipReverse hp,
          mem_flipReverse_iff.mpr (by simpa using hxp)⟩)
    · rintro (h1 | h2 | ⟨p, hp, hxp⟩)
      · exact Or.inr (Or.inl (by rw [← SignedNode.flip_flip x, h1]))
      · exact Or.inl (by rw [← SignedNode.flip_flip x, h2, SignedNode.flip_flip])
      · exact Or.inr (Or.inr ⟨flipReverse p, by simpa using isDipath_double_flipReverse hp,
          mem_flipReverse_iff.mpr hxp⟩)
  · simp only [weakSuperbubbleComponent_adj, double_adj_flip]
    constructor
    · rintro ⟨hxy, p, hp, hmem⟩
      refine ⟨hxy, flipReverse p, by simpa using isDipath_double_flipReverse hp, ?_⟩
      rw [zip_tail_flipReverse, List.mem_reverse, List.mem_map]
      exact ⟨(x, y), hmem, rfl⟩
    · rintro ⟨hxy, p, hp, hmem⟩
      refine ⟨hxy, flipReverse p, by simpa using isDipath_double_flipReverse hp, ?_⟩
      rw [zip_tail_flipReverse, List.mem_reverse, List.mem_map]
      exact ⟨(y.flip, x.flip), hmem, by simp⟩

/-- Skew-symmetry of `IsWeakSuperbubbleSimplifiedAB` in `G.double`. -/
theorem double_isWeakSuperbubbleSimplifiedAB_iff_flip (G : BidirectedGraph V)
    (ua vb : SignedNode V) :
    IsWeakSuperbubbleSimplifiedAB G.double ua vb.flip ↔
      IsWeakSuperbubbleSimplifiedAB G.double vb ua.flip := by
  have hcomp := weakSuperbubbleComponent_double_flip G ua vb
  have hfwd : ∀ a b : SignedNode V, IsWeakSuperbubbleSimplifiedAB G.double a b.flip →
      IsWeakSuperbubbleSimplifiedAB G.double b a.flip := by
    intro a b ⟨hne, ⟨p, hp⟩, hsep, hacyc⟩
    have hc := weakSuperbubbleComponent_double_flip G a b
    refine ⟨fun h => hne (by rw [← SignedNode.flip_flip a, ← h]),
      ⟨flipReverse p, by simpa using isDipath_double_flipReverse hp⟩, ?_, ?_⟩
    · intro x y hxy hnot
      have hnot' : ¬(weakSuperbubbleComponent G.double a b.flip).Adj y.flip x.flip := fun h =>
        hnot (by simpa using (hc.2 y.flip x.flip).mp h)
      have hxy' : G.double.Adj y.flip x.flip := (double_adj_flip G x y).mpr hxy
      have ⟨hy, hx⟩ := hsep y.flip x.flip hxy' hnot'
      refine ⟨fun hx' => ?_, fun hy' => ?_⟩
      · have h1 := hx ((hc.1 x.flip).mpr (by simpa using hx'))
        rw [← SignedNode.flip_flip x, h1]
      · have h1 := hy ((hc.1 y.flip).mpr (by simpa using hy'))
        rw [← SignedNode.flip_flip y, h1, SignedNode.flip_flip]
    · intro w c ⟨hc_w, hc_l⟩
      have hwG : G.IsWalk w w c :=
        isDiwalk_mono hc_w fun x y hxy =>
          (weakSuperbubbleComponent G.double b a.flip).adj_sub
            ((Digraph.isChain_iff_forall_mem_zip_tail.mp hc_w.2.2) (x, y) hxy)
      have hrevG : G.IsWalk w.flip w.flip (flipReverse c) := isWalk_flipReverse hwG
      refine hacyc w.flip (flipReverse c)
        ⟨isDiwalk_mono (G := G.double) hrevG fun x y hxy => ?_, by simpa using hc_l⟩
      rw [zip_tail_flipReverse, List.mem_reverse, List.mem_map] at hxy
      obtain ⟨⟨r, s⟩, hrs, heq⟩ := hxy
      have h1 : x = s.flip := (Prod.mk.inj heq).1.symm
      have h2 : y = r.flip := (Prod.mk.inj heq).2.symm
      subst h1; subst h2
      have hB := (Digraph.isChain_iff_forall_mem_zip_tail.mp hc_w.2.2) (r, s) hrs
      exact (hc.2 s.flip r.flip).mpr (by simpa using hB)
  exact ⟨hfwd ua vb, fun h => by simpa using hfwd vb ua h⟩

/-- Skew-symmetry of `IsWeakSuperbubbleSimplified` in `G.double`. -/
theorem double_isWeakSuperbubbleSimplified_iff_flip (G : BidirectedGraph V)
    (ua vb : SignedNode V) :
    IsWeakSuperbubbleSimplified G.double ua vb.flip ↔
      IsWeakSuperbubbleSimplified G.double vb ua.flip := by
  have hcomp := weakSuperbubbleComponent_double_flip G ua vb
  have hfwd : ∀ a b : SignedNode V, IsWeakSuperbubbleSimplified G.double a b.flip →
      IsWeakSuperbubbleSimplified G.double b a.flip := by
    intro a b ⟨hab, hmin⟩
    have hc := weakSuperbubbleComponent_double_flip G a b
    refine ⟨(double_isWeakSuperbubbleSimplifiedAB_iff_flip G a b).mp hab, ?_⟩
    intro w hw hwb hwa ⟨h1, h2⟩
    have hwf : w.flip ∈ (weakSuperbubbleComponent G.double a b.flip).verts :=
      (hc.1 w.flip).mpr (by simpa using hw)
    have hwf_a : w.flip ≠ a := fun h => hwa (by rw [← SignedNode.flip_flip w, h])
    have hwf_b : w.flip ≠ b.flip := fun h =>
      hwb (by rw [← SignedNode.flip_flip w, h, SignedNode.flip_flip])
    have h1' : IsWeakSuperbubbleSimplifiedAB G.double a w.flip := by
      simpa using (double_isWeakSuperbubbleSimplifiedAB_iff_flip G w a).mp h2
    have h2' : IsWeakSuperbubbleSimplifiedAB G.double w.flip b.flip := by
      simpa using (double_isWeakSuperbubbleSimplifiedAB_iff_flip G b w.flip).mp (by simpa using h1)
    exact hmin w.flip hwf hwf_a hwf_b ⟨h1', h2'⟩
  exact ⟨hfwd ua vb, fun h => by simpa using hfwd vb ua h⟩

end SkewSymmetry

section Equivalence

variable {V : Type*}

private theorem getElem_mem_tail {α : Type*} {l : List α} {i : ℕ}
    (hi : i < l.length) (hpos : 0 < i) : l[i]'hi ∈ l.tail := by
  cases l with
  | nil => simp at hi
  | cons a r =>
    cases i with
    | zero => omega
    | succ i' => exact List.getElem_mem _

/-- Every walk inside an acyclic `Digraph` is automatically `Nodup`. -/
private theorem nodup_of_isDiwalk_of_isDigraphAcyclic {D : Digraph V} (hacyc : IsDigraphAcyclic D)
    {s t : V} {w : List V} (hw : IsDiwalk D s t w) : w.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hlt : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  obtain ⟨a, b, ha, hb, hab, heq⟩ :
      ∃ (a b : ℕ) (ha : a < w.length) (hb : b < w.length), a < b ∧ w[a]'ha = w[b]'hb := by
    rcases hlt with h1 | h1
    · exact ⟨i.val, j.val, i.isLt, j.isLt, h1, hij⟩
    · exact ⟨j.val, i.val, j.isLt, i.isLt, h1, hij.symm⟩
  let sub := (w.drop a).take (b - a + 1)
  have hlen_sub : sub.length = b - a + 1 := by simp [sub]; omega
  have hhead_sub : sub.head? = some (w[a]'ha) := by
    cases hsub : sub with
    | nil => rw [hsub] at hlen_sub; simp at hlen_sub
    | cons d ds =>
      have h0 : sub[0]'(by omega) = d := by simp [hsub]
      simp only [sub, List.getElem_take, List.getElem_drop, Nat.add_zero] at h0
      simp [← h0]
  have hlast_sub : sub.getLast? = some (w[a]'ha) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1
    simp only [sub, List.getElem_take, List.getElem_drop, hlen_sub, Nat.add_sub_cancel]
    simpa [Nat.add_sub_cancel' hab.le] using heq.symm
  exact hacyc (w[a]'ha) sub ⟨⟨hhead_sub, hlast_sub, (hw.2.2.drop a).take (b - a + 1)⟩, by omega⟩

/-- Forward AB implication: if `{ua, vb}` satisfies simplified ultrabubble (a)+(b)+reachability in
`G`, then `(ua, vb.flip)` satisfies simplified weak superbubble (a)+(b)+reachability in `G.double`,
AND its weak superbubble component contains at most one sign of each vertex. -/
theorem isWeakSuperbubbleSimplifiedAB_double_of_ultrabubbleAB {G : BidirectedGraph V}
    {ua vb : SignedNode V} (h : IsUltrabubbleSimplifiedAB G ua vb) :
    IsWeakSuperbubbleSimplifiedAB G.double ua vb.flip ∧
      ∀ x ∈ (weakSuperbubbleComponent G.double ua vb.flip).verts,
        x.flip ∉ (weakSuperbubbleComponent G.double ua vb.flip).verts := by
  obtain ⟨hne, ⟨p₀, hp₀⟩, hsep, hacyc⟩ := h
  let B := ultrabubbleComponent G ua vb
  let B' := weakSuperbubbleComponent G.double ua vb.flip
  -- Every `G.double` dipath from `ua` to `vb.flip` stays in `B` and is a bidirected path in `G`!
  have hdipath_is_path : ∀ p, G.double.IsDipath ua vb.flip p → G.IsPath ua vb.flip p := by
    intro p hp
    have hwB : B.toBidirectedGraph.IsWalk ua vb.flip p := by
      refine isDiwalk_mono (G := G.double) (H := B.toBidirectedGraph.double)
        (isDiwalk_of_isDipath hp) fun a b hab => ?_
      -- Induct on the position of `(a, b)` along `p`:
      suffices ∀ (k : ℕ) (hk : k + 1 < p.length),
          B.Edge s(p[k]'(by omega), (p[k + 1]'hk).flip) by
        obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail_iff_exists_getElem.mp hab
        exact this i hi
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have hpk_B : (p[k]'(by omega)).1 ∈ B.verts := by
          cases k with
          | zero =>
            have h0 : p[0]'(by omega) = ua := by
              cases p with
              | nil => simp at hk
              | cons c r => exact Option.some.inj hp.2.1
            rw [h0]; exact Or.inl rfl
          | succ k' =>
            exact (B.edge_mem_verts (ih k' (by omega) (by omega))).2
        have hpair : (p[k]'(by omega), p[k + 1]'hk) ∈ p.zip p.tail :=
          mem_zip_tail_iff_exists_getElem.mpr ⟨k, hk, rfl, rfl⟩
        have hedge : G.Edge s(p[k]'(by omega), (p[k + 1]'hk).flip) :=
          (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) _ hpair
        by_contra hnot
        rcases hsep _ _ hedge hnot hpk_B with h1 | h2
        · -- `p[k] = ua.flip`: prefix `p.take (k + 1)` is a proper cycloid `ua ⇝ ua.flip` in `B`!
          have hpre_w : B.toBidirectedGraph.IsWalk ua ua.flip (p.take (k + 1)) := by
            refine ⟨?_, ?_, ?_⟩
            · cases p with
              | nil => simp at hk
              | cons c r => simpa using hp.2.1
            · rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega)]
              simp only [Nat.add_sub_cancel]
              rw [List.getElem?_eq_getElem (by rw [List.length_take]; omega), List.getElem_take]
              exact congrArg some h1
            · refine Digraph.isChain_iff_forall_mem_zip_tail.mpr fun e he => ?_
              obtain ⟨j, hj, hj1, hj2⟩ := mem_zip_tail_iff_exists_getElem.mp he
              rw [List.length_take, Nat.min_eq_left (by omega)] at hj
              rw [← hj1, ← hj2]
              simp only [List.getElem_take]
              exact ih j (by omega) (by omega)
          have hlen2 : 2 ≤ (p.take (k + 1)).length := by
            rw [List.length_take, Nat.min_eq_left (by omega)]
            by_contra hk0
            have hk_eq : k = 0 := by omega
            subst hk_eq
            have h0 : p[0]'(by omega) = ua := by
              cases p with
              | nil => simp at hk
              | cons c r => exact Option.some.inj hp.2.1
            exact SignedNode.ne_flip ua (h0.symm.trans h1)
          exact hacyc ua.1 ua.2 ua.2.flip _ ⟨hpre_w, hlen2⟩
        · -- `p[k] = vb.flip`: impossible since `p` is `Nodup` and ends at `vb.flip`.
          have hlast : p[p.length - 1]'(by omega) = vb.flip := by
            have hgl := hp.2.2.1
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hgl
            exact Option.some.inj hgl
          have hinj := List.nodup_iff_injective_getElem.mp hp.1
          have hfin : (⟨k, by omega⟩ : Fin p.length) = ⟨p.length - 1, by omega⟩ :=
            hinj (h2.trans hlast.symm)
          have : k = p.length - 1 := Fin.mk.inj hfin
          omega
    have hpB := isPath_of_isWalk_of_isAcyclic hacyc hwB
    exact ⟨isDiwalk_of_isDipath hp, hpB.2⟩
  -- Every vertex `x ∈ B'.verts` has `x.1 ∈ B.verts`, and `B'.verts` never contains both `x` and
  -- `x.flip`!
  have hsub_v : ∀ x ∈ B'.verts, x.1 ∈ B.verts := by
    rintro x (rfl | rfl | ⟨p, hp, hxp⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨p, hdipath_is_path p hp, x, hxp, rfl⟩)
  have hsub_e : ∀ x y, B'.Adj x y → B.Edge s(x, y.flip) := by
    rintro x y ⟨hxy, p, hp, hmem⟩
    exact ⟨hxy, p, hdipath_is_path p hp, mem_walkEdges_iff.mpr ⟨x, y, hmem, rfl⟩⟩
  have hdisj : ∀ x ∈ B'.verts, x.flip ∉ B'.verts := by
    intro x hx hxf
    have hreach_B : ∀ z ∈ B'.verts, ∃ w, B.toBidirectedGraph.IsWalk ua z w := by
      rintro z (hz | hz | ⟨p, hp, hzp⟩)
      · subst z; exact ⟨[ua], ⟨rfl, rfl, by simp⟩⟩
      · subst z; exact ⟨p₀, isDiwalk_mono (G := G.double) (H := B.toBidirectedGraph.double) hp₀.1
          fun a b hab => ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hp₀.1.2.2) _ hab,
            p₀, hp₀, mem_walkEdges_iff.mpr ⟨a, b, hab, rfl⟩⟩⟩
      · have hpG := hdipath_is_path p hp
        obtain ⟨p₁, -, h1, -, -, -, -, h1e, -⟩ :=
          split_isDiwalk_at_mem (G := G.double) hpG.1 hzp
        exact ⟨p₁, isDiwalk_mono (G := G.double) (H := B.toBidirectedGraph.double) h1
          fun a b hab => ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hpG.1.2.2) _ (h1e _ hab),
            p, hpG, mem_walkEdges_iff.mpr ⟨a, b, h1e _ hab, rfl⟩⟩⟩
    obtain ⟨w₁, hw₁⟩ := hreach_B x hx
    obtain ⟨w₂, hw₂⟩ := hreach_B x.flip hxf
    have hw₂_rev : B.toBidirectedGraph.IsWalk x ua.flip (flipReverse w₂) := by
      simpa using isWalk_flipReverse hw₂
    have hcyc := isDiwalk_append_tail (G := B.toBidirectedGraph.double) hw₁ hw₂_rev
    have hlen : 2 ≤ (w₁ ++ (flipReverse w₂).tail).length := by
      cases hw_eq : w₁ ++ (flipReverse w₂).tail with
      | nil => rw [hw_eq] at hcyc; simp [isDiwalk_iff] at hcyc
      | cons a r =>
        cases r with
        | nil =>
          rw [hw_eq] at hcyc
          have h1 : a = ua := Option.some.inj hcyc.1
          have h2 : a = ua.flip := Option.some.inj (by simpa using hcyc.2.1)
          exact absurd (h1.symm.trans h2) (SignedNode.ne_flip ua)
        | cons _ _ => simp
    exact hacyc ua.1 ua.2 ua.2.flip _ ⟨hcyc, hlen⟩
  refine ⟨⟨fun h => hne (by simpa using congrArg Prod.fst h),
    ⟨p₀, isDipath_double_of_isPath hp₀⟩, ?_, ?_⟩, hdisj⟩
  · -- Separability of `B'`
    intro x y hxy hnot
    constructor
    · intro hx
      by_contra hxv
      by_cases hB : B.Edge s(x, y.flip)
      · obtain ⟨_, p, hp, hpe⟩ := hB
        obtain ⟨a, b, hab, heq⟩ := mem_walkEdges_iff.mp hpe
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, hb⟩ | ⟨h1, h2⟩
        · have hyb : b = y := by rw [← SignedNode.flip_flip b, ← hb, SignedNode.flip_flip]
          subst hyb
          exact hnot ⟨hxy, p, isDipath_double_of_isPath hp, hab⟩
        · have hxf : x.flip = b := by rw [h1, SignedNode.flip_flip]
          have hxf_B' : x.flip ∈ B'.verts :=
            Or.inr (Or.inr ⟨p, isDipath_double_of_isPath hp, hxf ▸ (mem_of_mem_zip_tail hab).2⟩)
          exact hdisj x hx hxf_B'
      · rcases hsep x y.flip hxy hB (hsub_v x hx) with rfl | rfl
        · exact hdisj ua (Or.inl rfl) hx
        · exact hxv rfl
    · intro hy
      by_contra hyu
      by_cases hB : B.Edge s(y.flip, x)
      · obtain ⟨_, p, hp, hpe⟩ := hB
        obtain ⟨a, b, hab, heq⟩ := mem_walkEdges_iff.mp hpe
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hyf_B' : y.flip ∈ B'.verts :=
            Or.inr (Or.inr ⟨p, isDipath_double_of_isPath hp, h1 ▸ (mem_of_mem_zip_tail hab).1⟩)
          exact hdisj y hy hyf_B'
        · have hyb : b = y := by rw [← SignedNode.flip_flip b, ← h1, SignedNode.flip_flip]
          subst h2; subst hyb
          exact hnot ⟨hxy, p, isDipath_double_of_isPath hp, hab⟩
      · have hG_yx : G.Edge s(y.flip, x) := by simpa [Sym2.eq_swap] using hxy
        rcases hsep y.flip x hG_yx hB (by simpa using hsub_v y hy) with h1 | h2
        · exact hyu (by rw [← SignedNode.flip_flip y, h1, SignedNode.flip_flip])
        · have hvb_eq : y = vb := by rw [← SignedNode.flip_flip y, h2, SignedNode.flip_flip]
          exact hdisj vb.flip (Or.inr (Or.inl rfl)) (by simpa [hvb_eq] using hy)
  · -- Acyclicity of `B'`
    intro w c ⟨hc_w, hc_l⟩
    exact hacyc w.1 w.2 w.2 c ⟨isDiwalk_mono (G := B'.toDigraph) (H := B.toBidirectedGraph.double)
      hc_w fun a b hab =>
        hsub_e a b ((Digraph.isChain_iff_forall_mem_zip_tail.mp hc_w.2.2) (a, b) hab), hc_l⟩

/-- Backward AB implication under disjointness (`V(B') ∩ V(C') = ∅`): if `(ua, vb.flip)` satisfies
simplified weak superbubble (a)+(b)+reachability in `G.double` with `ua.1 ≠ vb.1` and
`∀ x ∈ B'.verts, x.flip ∉ B'.verts`, then `{ua, vb}` satisfies simplified ultrabubble
(a)+(b)+reachability in `G`! -/
theorem isUltrabubbleSimplifiedAB_of_double_disjoint {G : BidirectedGraph V}
    {ua vb : SignedNode V} (hne : ua.1 ≠ vb.1)
    (hAB : IsWeakSuperbubbleSimplifiedAB G.double ua vb.flip)
    (hdisj : ∀ x ∈ (weakSuperbubbleComponent G.double ua vb.flip).verts,
      x.flip ∉ (weakSuperbubbleComponent G.double ua vb.flip).verts) :
    IsUltrabubbleSimplifiedAB G ua vb := by
  let B' := weakSuperbubbleComponent G.double ua vb.flip
  let C' := weakSuperbubbleComponent G.double vb ua.flip
  let B := ultrabubbleComponent G ua vb
  have hcomp_flip := weakSuperbubbleComponent_double_flip G ua vb
  -- Every `G.double` dipath from `ua` to `vb.flip` is a bidirected path in `G`!
  have hdipath_to_path : ∀ p, G.double.IsDipath ua vb.flip p → G.IsPath ua vb.flip p := by
    intro p hp
    refine ⟨isDiwalk_of_isDipath hp, ?_⟩
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne_ij
    have hlen_m : (p.map Prod.fst).length = p.length := List.length_map _
    have hi : i.val < p.length := hlen_m ▸ i.isLt
    have hj : j.val < p.length := hlen_m ▸ j.isLt
    have hfst : (p[i.val]'hi).1 = (p[j.val]'hj).1 := by simpa using hij
    have hneq : p[i.val]'hi ≠ p[j.val]'hj := fun hEq => by
      have hinj := List.nodup_iff_injective_getElem.mp hp.1
      have hfin : (⟨i.val, hi⟩ : Fin p.length) = ⟨j.val, hj⟩ := hinj hEq
      exact hne_ij (Fin.ext (Fin.mk.inj hfin))
    have hfl : p[j.val]'hj = (p[i.val]'hi).flip := by
      rcases SignedNode.eq_or_eq_flip_of_fst_eq hfst with h1 | h1
      · exact absurd h1.symm hneq
      · exact h1
    exact hdisj (p[i.val]'hi) (Or.inr (Or.inr ⟨p, hp, List.getElem_mem hi⟩))
      (hfl ▸ Or.inr (Or.inr ⟨p, hp, List.getElem_mem hj⟩))
  -- Exact correspondence between `B` and `B'`!
  have hB_verts : ∀ w : V, w ∈ B.verts ↔ ∃ α : Sign, (w, α) ∈ B'.verts := by
    intro w
    constructor
    · rintro (rfl | rfl | ⟨p, hp, s, hs, rfl⟩)
      · exact ⟨ua.2, Or.inl rfl⟩
      · exact ⟨vb.2.flip, Or.inr (Or.inl rfl)⟩
      · exact ⟨s.2, Or.inr (Or.inr ⟨p, isDipath_double_of_isPath hp, hs⟩)⟩
    · rintro ⟨α, hα⟩
      rcases hα with h1 | h2 | ⟨p, hp, hmem⟩
      · exact Or.inl (congrArg Prod.fst h1)
      · exact Or.inr (Or.inl (by simpa using congrArg Prod.fst h2))
      · exact Or.inr (Or.inr ⟨p, hdipath_to_path p hp, (w, α), hmem, rfl⟩)
  have hB_edge : ∀ x y : SignedNode V, B.Edge s(x, y) ↔ B'.Adj x y.flip ∨ B'.Adj y x.flip := by
    intro x y
    constructor
    · rintro ⟨hxy, p, hp, hpe⟩
      obtain ⟨a, b, hab, heq⟩ := mem_walkEdges_iff.mp hpe
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, hb⟩ | ⟨h1, h2⟩
      · have hby : b = y.flip := by rw [← SignedNode.flip_flip b, ← hb]
        subst hby
        exact Or.inl ⟨by simpa using hxy, p, isDipath_double_of_isPath hp, hab⟩
      · have hbx : b = x.flip := by rw [← SignedNode.flip_flip b, ← h1]
        subst hbx; subst h2
        exact Or.inr ⟨by simpa [Sym2.eq_swap] using hxy, p, isDipath_double_of_isPath hp, hab⟩
    · rintro (⟨hxy, p, hp, hab⟩ | ⟨hyx, p, hp, hab⟩)
      · exact ⟨by simpa using hxy, p, hdipath_to_path p hp,
          mem_walkEdges_iff.mpr ⟨x, y.flip, hab, by simp⟩⟩
      · exact ⟨by simpa [Sym2.eq_swap] using hyx, p, hdipath_to_path p hp,
          mem_walkEdges_iff.mpr ⟨y, x.flip, hab, by simp [Sym2.eq_swap]⟩⟩
  obtain ⟨p₀, hp₀⟩ := hAB.2.1
  refine ⟨hne, ⟨p₀, hdipath_to_path p₀ hp₀⟩, ?_, ?_⟩
  · -- Separability of `B`
    intro x y hxy hnot hxB
    obtain ⟨α, hα⟩ := (hB_verts x.1).mp hxB
    have hx_or : x ∈ B'.verts ∨ x.flip ∈ B'.verts := by
      rcases Sign.eq_or_eq_flip x.2 α with h | h
      · exact Or.inl (by rcases x with ⟨x1, x2⟩; dsimp only at h; subst h; exact hα)
      · exact Or.inr (by rcases x with ⟨x1, x2⟩; dsimp only at h; subst h; exact hα)
    rcases hx_or with hx' | hxf'
    · have hnot' : ¬B'.Adj x y.flip := fun h => hnot ((hB_edge x y).mpr (Or.inl h))
      exact Or.inr ((hAB.2.2.1 x y.flip (by simpa using hxy) hnot').1 hx')
    · have hnot' : ¬B'.Adj y x.flip := fun h => hnot ((hB_edge x y).mpr (Or.inr h))
      have hG_yx : G.double.Adj y x.flip := by simpa [Sym2.eq_swap] using hxy
      have hxf_eq : x.flip = ua := (hAB.2.2.1 y x.flip hG_yx hnot').2 hxf'
      exact Or.inl (by rw [← SignedNode.flip_flip x, hxf_eq])
  · -- Acyclicity of `B`: any proper walk in `B` stays entirely in `B'` or entirely in `C'`!
    intro v α β w ⟨hw, hlen⟩
    have hall_BC : ∀ a b, (a, b) ∈ w.zip w.tail → B'.Adj a b ∨ C'.Adj a b := by
      intro a b hab
      have hBstep : B.Edge s(a, b.flip) :=
        (Digraph.isChain_iff_forall_mem_zip_tail.mp hw.2.2) (a, b) hab
      rcases (hB_edge a b.flip).mp hBstep with h1 | h2
      · exact Or.inl (by simpa using h1)
      · exact Or.inr (by simpa using (hcomp_flip.2 b.flip a.flip).mp h2)
    have hBC_disj : ∀ z, z ∈ B'.verts → z ∉ C'.verts := fun z hzB hzC =>
      hdisj z hzB ((hcomp_flip.1 z.flip).mpr (by simpa using hzC))
    -- Decide side from the first arc `(a₀, b₀)` of `w`:
    cases w with
    | nil => simp at hlen
    | cons a₀ r =>
      have ha₀ : a₀ = (v, α) := Option.some.inj hw.1
      subst a₀
      cases r with
      | nil => simp at hlen
      | cons b₀ r' =>
        have hstep0 : B'.Adj (v, α) b₀ ∨ C'.Adj (v, α) b₀ := hall_BC _ _ List.mem_cons_self
        rcases hstep0 with hB0 | hC0
        · -- Every vertex and arc of `(v, α) :: b₀ :: r'` lies in `B'`!
          have hinB' : ∀ a b, (a, b) ∈ ((v, α) :: b₀ :: r').zip (b₀ :: r') → B'.Adj a b := by
            suffices ∀ (k : ℕ) (hk : k + 1 < ((v, α) :: b₀ :: r').length),
                B'.Adj (((v, α) :: b₀ :: r')[k]'(by omega)) (((v, α) :: b₀ :: r')[k + 1]'hk) by
              intro a b hab
              obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail_iff_exists_getElem.mp hab
              exact this i hi
            intro k
            induction k with
            | zero => intro _; exact hB0
            | succ k ih =>
              intro hk
              have hprev := ih (by omega)
              have hkB : ((v, α) :: b₀ :: r')[k + 1]'(by omega) ∈ B'.verts := B'.right_mem hprev
              have hpair : (((v, α) :: b₀ :: r')[k + 1]'(by omega),
                  ((v, α) :: b₀ :: r')[k + 2]'hk) ∈ ((v, α) :: b₀ :: r').zip (b₀ :: r') :=
                mem_zip_tail_iff_exists_getElem.mpr ⟨k + 1, hk, rfl, rfl⟩
              rcases hall_BC _ _ hpair with h1 | h2
              · exact h1
              · exact absurd (C'.left_mem h2) (hBC_disj _ hkB)
          have hvb_B' : (v, β) ∈ B'.verts := by
            have hk_lt : r'.length + 1 < ((v, α) :: b₀ :: r').length := by simp
            have hlast : ((v, α) :: b₀ :: r')[r'.length + 1]'hk_lt = (v, β) := by
              have hgl := hw.2.1
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp)] at hgl
              exact Option.some.inj hgl
            have hpair : (((v, α) :: b₀ :: r')[r'.length]'(by simp; omega), (v, β)) ∈
                ((v, α) :: b₀ :: r').zip (b₀ :: r') :=
              mem_zip_tail_iff_exists_getElem.mpr ⟨r'.length, hk_lt, rfl, hlast⟩
            exact B'.right_mem (hinB' _ _ hpair)
          have hαβ : α = β := by
            rcases Sign.eq_or_eq_flip α β with rfl | hfl
            · rfl
            · exact absurd (by simpa [hfl] using hvb_B') (hdisj (v, α) (B'.left_mem hB0))
          subst hαβ
          exact hAB.2.2.2 (v, α) ((v, α) :: b₀ :: r')
            ⟨isDiwalk_mono (G := B.toBidirectedGraph.double) (H := B'.toDigraph) hw hinB', hlen⟩
        · -- Every vertex and arc of `(v, α) :: b₀ :: r'` lies in `C'`!
          have hinC' : ∀ a b, (a, b) ∈ ((v, α) :: b₀ :: r').zip (b₀ :: r') → C'.Adj a b := by
            suffices ∀ (k : ℕ) (hk : k + 1 < ((v, α) :: b₀ :: r').length),
                C'.Adj (((v, α) :: b₀ :: r')[k]'(by omega)) (((v, α) :: b₀ :: r')[k + 1]'hk) by
              intro a b hab
              obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail_iff_exists_getElem.mp hab
              exact this i hi
            intro k
            induction k with
            | zero => intro _; exact hC0
            | succ k ih =>
              intro hk
              have hprev := ih (by omega)
              have hkC : ((v, α) :: b₀ :: r')[k + 1]'(by omega) ∈ C'.verts := C'.right_mem hprev
              have hpair : (((v, α) :: b₀ :: r')[k + 1]'(by omega),
                  ((v, α) :: b₀ :: r')[k + 2]'hk) ∈ ((v, α) :: b₀ :: r').zip (b₀ :: r') :=
                mem_zip_tail_iff_exists_getElem.mpr ⟨k + 1, hk, rfl, rfl⟩
              rcases hall_BC _ _ hpair with h1 | h2
              · exact absurd hkC (hBC_disj _ (B'.left_mem h1))
              · exact h2
          have hvb_C' : (v, β) ∈ C'.verts := by
            have hk_lt : r'.length + 1 < ((v, α) :: b₀ :: r').length := by simp
            have hlast : ((v, α) :: b₀ :: r')[r'.length + 1]'hk_lt = (v, β) := by
              have hgl := hw.2.1
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp)] at hgl
              exact Option.some.inj hgl
            have hpair : (((v, α) :: b₀ :: r')[r'.length]'(by simp; omega), (v, β)) ∈
                ((v, α) :: b₀ :: r').zip (b₀ :: r') :=
              mem_zip_tail_iff_exists_getElem.mpr ⟨r'.length, hk_lt, rfl, hlast⟩
            exact C'.right_mem (hinC' _ _ hpair)
          have hαβ : α = β := by
            have ha_B' : (v, α.flip) ∈ B'.verts := (hcomp_flip.1 (v, α.flip)).mpr
              (by simpa using C'.left_mem hC0)
            have hb_B' : (v, β.flip) ∈ B'.verts := (hcomp_flip.1 (v, β.flip)).mpr
              (by simpa using hvb_C')
            rcases Sign.eq_or_eq_flip α β with rfl | hfl
            · rfl
            · exact absurd (by simpa [hfl] using hb_B') (hdisj (v, α.flip) ha_B')
          subst hαβ
          have hC_acyc := ((double_isWeakSuperbubbleSimplifiedAB_iff_flip G ua vb).mp hAB).2.2.2
          exact hC_acyc (v, α) ((v, α) :: b₀ :: r')
            ⟨isDiwalk_mono (G := B.toBidirectedGraph.double) (H := C'.toDigraph) hw hinC', hlen⟩

/-- **Key disjointness lemma:** For any minimal weak superbubble `(ua, vb.flip)` in `G.double`
with `ua.1 ≠ vb.1`, its weak superbubble component `B'` cannot contain `ua.flip`. -/
private theorem double_weakSuperbubble_not_mem_flip_start {G : BidirectedGraph V}
    {ua vb : SignedNode V} (hne : ua.1 ≠ vb.1)
    (hS : IsWeakSuperbubbleSimplified G.double ua vb.flip) :
    ua.flip ∉ (weakSuperbubbleComponent G.double ua vb.flip).verts := by
  intro huf
  let B' := weakSuperbubbleComponent G.double ua vb.flip
  let B₁ := weakSuperbubbleComponent G.double ua ua.flip
  have huf_ne_ua : ua.flip ≠ ua := (SignedNode.ne_flip ua).symm
  have huf_ne_vbf : ua.flip ≠ vb.flip := fun h => hne (by simpa using congrArg Prod.fst h)
  -- Take a `ua`–`vb.flip` dipath `q` through `ua.flip`, split into `q₁` (`ua ⇝ ua.flip`) and
  -- `q₂` (`ua.flip ⇝ vb.flip`).
  obtain ⟨q, hq, huf_q⟩ : ∃ q, G.double.IsDipath ua vb.flip q ∧ ua.flip ∈ q := by
    rcases huf with h1 | h2 | h
    · exact absurd h1 huf_ne_ua
    · exact absurd h2 huf_ne_vbf
    · exact h
  obtain ⟨q₁, q₂, hq₁, hq₂, hq_eq, -, -, hq₁_e, hq₂_e⟩ :=
    split_isDiwalk_at_mem (isDiwalk_of_isDipath hq) huf_q
  have hq₁_path : G.double.IsDipath ua ua.flip q₁ := isDipath_iff_nodup_isDiwalk.mpr ⟨by
    have hpre : q₁ <+: q := by rw [hq_eq]; exact List.prefix_append _ _
    exact hq.1.sublist hpre.sublist, hq₁⟩
  have hq₂_B' : IsDiwalk B'.toDigraph ua.flip vb.flip q₂ :=
    isDiwalk_mono hq₂ fun a b hab =>
      ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hq.2.2.2) _ (hq₂_e _ hab), q, hq, hq₂_e _ hab⟩
  -- Every `ua`–`ua.flip` dipath `p` in `G.double` avoids `vb.flip` (else `p₂ ++ q₂.tail` is a
  -- proper cycle in `B'`), and therefore `B₁ ⊆ B'`!
  have hB1_avoid_vbf : ∀ p, G.double.IsDipath ua ua.flip p → vb.flip ∉ p := by
    intro p hp hvbp
    obtain ⟨p₁, p₂, hp₁, hp₂, hp_eq, -, -, -, -⟩ :=
      split_isDiwalk_at_mem (isDiwalk_of_isDipath hp) hvbp
    have hua_not_p2 : ua ∉ p₂.tail := by
      cases p₂ with
      | nil => simp [isDiwalk_iff] at hp₂
      | cons a r =>
        simp only [List.tail_cons] at hp_eq ⊢
        have hnd := hp.1
        rw [hp_eq, List.nodup_append] at hnd
        intro hr
        exact hnd.2.2 ua (head_mem_of_isDiwalk hp₁) ua hr rfl
    -- By reverse separability of `B'`, `p₂` (ending at `ua.flip ∈ B'.verts`, avoiding `ua`)
    -- stays inside `B'`!
    have hp2_B' : IsDiwalk B'.toDigraph vb.flip ua.flip p₂ := by
      refine isDiwalk_mono hp₂ fun a b hab => ?_
      -- Use reverse-digraph trick via `exists_crossing_arc_in` or induction from the end:
      suffices ∀ (k : ℕ) (hk : k < p₂.length),
          p₂[p₂.length - 1 - k]'(by omega) ∈ B'.verts ∧
          ∀ (hk' : p₂.length - 1 - k + 1 < p₂.length),
            B'.Adj (p₂[p₂.length - 1 - k]'(by omega)) (p₂[p₂.length - 1 - k + 1]'hk') by
        obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail_iff_exists_getElem.mp hab
        have hspec := (this (p₂.length - 1 - i) (by omega)).2
        have hidx : p₂.length - 1 - (p₂.length - 1 - i) = i := by omega
        simpa [hidx] using hspec (by omega)
      intro k
      induction k with
      | zero =>
        intro hk
        have hlast : p₂[p₂.length - 1]'(by omega) = ua.flip := by
          have hgl := hp₂.2.1
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hgl
          exact Option.some.inj hgl
        exact ⟨by simpa [hlast] using huf, fun hk' => by omega⟩
      | succ k ih =>
        intro hk
        have hprev := (ih (by omega)).1
        have hidx_pos : p₂.length - 1 - (k + 1) + 1 = p₂.length - 1 - k := by omega
        have hpair : (p₂[p₂.length - 1 - (k + 1)]'(by omega),
            p₂[p₂.length - 1 - k]'(by omega)) ∈ p₂.zip p₂.tail :=
          mem_zip_tail_iff_exists_getElem.mpr ⟨p₂.length - 1 - (k + 1), by omega, rfl,
            by simp [hidx_pos]⟩
        have hadj : G.double.Adj _ _ :=
          (Digraph.isChain_iff_forall_mem_zip_tail.mp hp₂.2.2) _ hpair
        have hne_ua : p₂[p₂.length - 1 - k]'(by omega) ≠ ua := fun hEq =>
          hua_not_p2 (hEq ▸ getElem_mem_tail (by omega) (by omega))
        have hB'_arc : B'.Adj (p₂[p₂.length - 1 - (k + 1)]'(by omega))
            (p₂[p₂.length - 1 - k]'(by omega)) := by
          by_contra hnot
          exact hne_ua ((hS.1.2.2.1 _ _ hadj hnot).2 hprev)
        refine ⟨B'.left_mem hB'_arc, fun _ => ?_⟩
        simpa [hidx_pos] using hB'_arc
    have hcyc := isDiwalk_append_tail hp2_B' hq₂_B'
    have hlen : 2 ≤ (p₂ ++ q₂.tail).length := by
      cases p₂ with
      | nil => simp [isDiwalk_iff] at hp₂
      | cons a r =>
        cases r with
        | nil =>
          have h1 := Option.some.inj hp₂.1
          have h2 := Option.some.inj (by simpa using hp₂.2.1)
          exact absurd (h1.symm.trans h2).symm huf_ne_vbf
        | cons _ _ =>
          rw [length_append_tail_of_isDiwalk hq₂_B']
          have hq2_pos : 1 ≤ q₂.length := by
            cases q₂ with
            | nil => simp [isDiwalk_iff] at hq₂
            | cons _ _ => simp
          simp only [List.length_cons]
          omega
    exact hS.1.2.2.2 vb.flip _ ⟨hcyc, hlen⟩
  have hB1_sub : (∀ z ∈ B₁.verts, z ∈ B'.verts) ∧ ∀ a b, B₁.Adj a b → B'.Adj a b := by
    have hp_B' : ∀ {p : List (SignedNode V)}, G.double.IsDipath ua ua.flip p →
        (∀ z ∈ p, z ∈ B'.verts) ∧ ∀ a b, (a, b) ∈ p.zip p.tail → B'.Adj a b := by
      intro p hp
      have hv_not := hB1_avoid_vbf p hp
      -- Induct forward from `ua ∈ B'.verts` using separability of `B'`
      have harc : ∀ a b, (a, b) ∈ p.zip p.tail → B'.Adj a b := by
        suffices ∀ (k : ℕ) (hk : k + 1 < p.length),
            p[k]'(by omega) ∈ B'.verts ∧ B'.Adj (p[k]'(by omega)) (p[k + 1]'hk) by
          intro a b hab
          obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail_iff_exists_getElem.mp hab
          exact (this i hi).2
        intro k
        induction k with
        | zero =>
          intro hk
          have h0 : p[0]'(by omega) = ua := by
            cases p with
            | nil => simp at hk
            | cons c r => exact Option.some.inj hp.2.1
          have hpair : (p[0]'(by omega), p[1]'hk) ∈ p.zip p.tail :=
            mem_zip_tail_iff_exists_getElem.mpr ⟨0, hk, rfl, rfl⟩
          have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) _ hpair
          refine ⟨h0 ▸ Or.inl rfl, ?_⟩
          by_contra hnot
          exact hv_not (((hS.1.2.2.1 _ _ hadj hnot).1 (h0 ▸ Or.inl rfl)) ▸
            List.getElem_mem (by omega))
        | succ k ih =>
          intro hk
          have hkB := B'.right_mem (ih (by omega)).2
          have hpair : (p[k + 1]'(by omega), p[k + 2]'hk) ∈ p.zip p.tail :=
            mem_zip_tail_iff_exists_getElem.mpr ⟨k + 1, hk, rfl, rfl⟩
          have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) _ hpair
          refine ⟨hkB, ?_⟩
          by_contra hnot
          exact hv_not (((hS.1.2.2.1 _ _ hadj hnot).1 hkB) ▸ List.getElem_mem (by omega))
      refine ⟨fun z hz => ?_, harc⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      cases i with
      | zero =>
        have h0 : p[0]'hi = ua := by
          cases p with
          | nil => simp at hi
          | cons c r => exact Option.some.inj hp.2.1
        exact h0 ▸ Or.inl rfl
      | succ i =>
        exact B'.right_mem (harc _ _ (mem_zip_tail_iff_exists_getElem.mpr ⟨i, hi, rfl, rfl⟩))
    refine ⟨?_, ?_⟩
    · rintro z (rfl | rfl | ⟨p, hp, hzp⟩)
      · exact Or.inl rfl
      · exact huf
      · exact (hp_B' hp).1 z hzp
    · rintro a b ⟨_, p, hp, hab⟩
      exact (hp_B' hp).2 a b hab
  -- Show `IsWeakSuperbubbleSimplifiedAB G.double ua ua.flip` using self-duality of `B₁`!
  have hB1_selfdual := weakSuperbubbleComponent_double_flip G ua ua
  have hB1_sep_in : ∀ x y, G.double.Adj x y → ¬B₁.Adj x y → y ∈ B₁.verts → y = ua := by
    intro x y hxy hnot hy1
    by_contra hy_ne_ua
    have hB'xy : B'.Adj x y := by
      by_contra hnotB'
      exact hy_ne_ua ((hS.1.2.2.1 x y hxy hnotB').2 (hB1_sub.1 y hy1))
    -- Walk in `B'` from `ua` to `x`:
    have hxB' : x ∈ B'.verts := B'.left_mem hB'xy
    obtain ⟨w₁, hw₁⟩ : ∃ w₁, IsDiwalk B'.toDigraph ua x w₁ := by
      rcases hxB' with hx | hx | ⟨r, hr, hxr⟩
      · subst x; exact ⟨[ua], ⟨rfl, rfl, by simp⟩⟩
      · subst x
        obtain ⟨r₀, hr₀⟩ := hS.1.2.1
        exact ⟨r₀, isDiwalk_mono (isDiwalk_of_isDipath hr₀) fun a b hab =>
          ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hr₀.2.2.2) _ hab, r₀, hr₀, hab⟩⟩
      · obtain ⟨r₁, -, hr₁, -, -, -, -, hr₁_e, -⟩ :=
          split_isDiwalk_at_mem (isDiwalk_of_isDipath hr) hxr
        exact ⟨r₁, isDiwalk_mono hr₁ fun a b hab =>
          ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hr.2.2.2) _ (hr₁_e _ hab),
            r, hr, hr₁_e _ hab⟩⟩
    -- Walk in `B₁ ⊆ B'` from `y` to `ua.flip`:
    obtain ⟨w₂, hw₂⟩ : ∃ w₂, IsDiwalk B'.toDigraph y ua.flip w₂ := by
      rcases hy1 with rfl | rfl | ⟨r, hr, hyr⟩
      · exact absurd rfl hy_ne_ua
      · exact ⟨[ua.flip], ⟨rfl, rfl, by simp⟩⟩
      · obtain ⟨-, r₂, -, hr₂, -, -, -, -, hr₂_e⟩ :=
          split_isDiwalk_at_mem (isDiwalk_of_isDipath hr) hyr
        exact ⟨r₂, isDiwalk_mono hr₂ fun a b hab =>
          hB1_sub.2 a b ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hr.2.2.2) _ (hr₂_e _ hab),
            r, hr, hr₂_e _ hab⟩⟩
    have hstep : IsDiwalk B'.toDigraph x y [x, y] := ⟨rfl, rfl, by simp [hB'xy]⟩
    have hcomb1 := isDiwalk_append_tail hw₁ hstep
    have hcomb := isDiwalk_append_tail hcomb1 hw₂
    have hnd := nodup_of_isDiwalk_of_isDigraphAcyclic hS.1.2.2.2 hcomb
    have hdipath : G.double.IsDipath ua ua.flip (w₁ ++ [x, y].tail ++ w₂.tail) :=
      isDipath_iff_nodup_isDiwalk.mpr ⟨hnd, isDiwalk_mono hcomb fun a b hab =>
        B'.adj_sub ((Digraph.isChain_iff_forall_mem_zip_tail.mp hcomb.2.2) (a, b) hab)⟩
    have hmem : (x, y) ∈ (w₁ ++ [x, y].tail ++ w₂.tail).zip
        (w₁ ++ [x, y].tail ++ w₂.tail).tail := by
      rw [zip_tail_append_tail hcomb1.2.1 hw₂.1, zip_tail_append_tail hw₁.2.1 hstep.1]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    exact hnot ⟨hxy, _, hdipath, hmem⟩
  have hB1_AB : IsWeakSuperbubbleSimplifiedAB G.double ua ua.flip := by
    refine ⟨SignedNode.ne_flip ua, ⟨q₁, hq₁_path⟩, ?_, ?_⟩
    · intro x y hxy hnot
      refine ⟨fun hx1 => ?_, hB1_sep_in x y hxy hnot⟩
      have hnot' : ¬B₁.Adj y.flip x.flip := fun h => hnot ((hB1_selfdual.2 x y).mpr h)
      have hxy' : G.double.Adj y.flip x.flip := (double_adj_flip G x y).mpr hxy
      have hxf_eq : x.flip = ua := hB1_sep_in y.flip x.flip hxy' hnot' ((hB1_selfdual.1 x).mp hx1)
      rw [← SignedNode.flip_flip x, hxf_eq]
    · intro z c ⟨hc_w, hc_l⟩
      exact hS.1.2.2.2 z c ⟨isDiwalk_mono hc_w fun a b hab =>
        hB1_sub.2 a b ((Digraph.isChain_iff_forall_mem_zip_tail.mp hc_w.2.2) (a, b) hab), hc_l⟩
  -- By `isWeakSuperbubbleSimplifiedAB_right_of_left`, `(ua.flip, vb.flip)` is also AB,
  -- contradicting minimality of `hS`!
  have hright :=
    isWeakSuperbubbleSimplifiedAB_right_of_left hS.1 huf huf_ne_ua huf_ne_vbf hB1_AB
  exact hS.2 ua.flip huf huf_ne_ua huf_ne_vbf ⟨hB1_AB, hright⟩

/-- **Key disjointness theorem:** For any minimal weak superbubble `(ua, vb.flip)` in `G.double`
with `ua.1 ≠ vb.1`, its weak superbubble component contains at most one sign of each node. -/
theorem double_weakSuperbubble_disjoint_flip {G : BidirectedGraph V} {ua vb : SignedNode V}
    (hne : ua.1 ≠ vb.1) (hS : IsWeakSuperbubbleSimplified G.double ua vb.flip) :
    ∀ x ∈ (weakSuperbubbleComponent G.double ua vb.flip).verts,
      x.flip ∉ (weakSuperbubbleComponent G.double ua vb.flip).verts := by
  let B' := weakSuperbubbleComponent G.double ua vb.flip
  let C' := weakSuperbubbleComponent G.double vb ua.flip
  have hcomp_flip := weakSuperbubbleComponent_double_flip G ua vb
  intro x hxB hxfB
  have hxC : x ∈ C'.verts := by simpa using (hcomp_flip.1 x.flip).mp hxfB
  -- `vb ∉ B'.verts` (by applying `double_weakSuperbubble_not_mem_flip_start` to `(vb, ua.flip)`!)
  have hvb_not_B' : vb ∉ B'.verts := by
    intro hvb
    have hT := (double_isWeakSuperbubbleSimplified_iff_flip G ua vb).mp hS
    exact double_weakSuperbubble_not_mem_flip_start hne.symm hT ((hcomp_flip.1 vb).mp hvb)
  -- Trace a `vb`–`x` dipath in `C'` from `vb ∉ B'.verts` to `x ∈ B'.verts`: must enter `B'` at
  -- `ua`, giving `ua ∈ C'.verts` and hence `ua.flip ∈ B'.verts`, contradiction!
  have hua_C : ua ∈ C'.verts := by
    rcases hxC with rfl | rfl | ⟨r, hr, hxr⟩
    · exact absurd hxB hvb_not_B'
    · exact absurd hxB (double_weakSuperbubble_not_mem_flip_start hne hS)
    · obtain ⟨r₁, -, hr₁, -, -, -, -, hr₁_e, -⟩ :=
        split_isDiwalk_at_mem (isDiwalk_of_isDipath hr) hxr
      obtain ⟨a, b, hab, ha, hb⟩ := exists_crossing_arc_in B'.verts hr₁ hvb_not_B' hxB
      have hnotB' : ¬B'.Adj a b := fun h => ha (B'.left_mem h)
      have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hr₁.2.2) (a, b) hab
      have hbu : b = ua := (hS.1.2.2.1 a b hadj hnotB').2 hb
      exact Or.inr (Or.inr ⟨r, hr, hbu ▸ (mem_of_mem_zip_tail (hr₁_e _ hab)).2⟩)
  exact double_weakSuperbubble_not_mem_flip_start hne hS ((hcomp_flip.1 ua.flip).mpr
    (by simpa using hua_C))

/-- **Theorem (`thm:equivalence`, `main.tex:695-699`):** `{ua, vb}` is an ultrabubble in `G` iff
`ua.1 ≠ vb.1` and both `(ua, vb.flip)` and `(vb, ua.flip)` are weak superbubbles in `G.double`. -/
theorem isUltrabubbleSimplified_iff_double_weakSuperbubble (G : BidirectedGraph V)
    (ua vb : SignedNode V) :
    IsUltrabubbleSimplified G ua vb ↔
      ua.1 ≠ vb.1 ∧
      IsWeakSuperbubbleSimplified G.double ua vb.flip ∧
      IsWeakSuperbubbleSimplified G.double vb ua.flip := by
  constructor
  · -- (⇒) Ultrabubble in `G` → weak superbubbles in `G.double`
    intro ⟨hab, hmin⟩
    obtain ⟨hAB', hdisj⟩ := isWeakSuperbubbleSimplifiedAB_double_of_ultrabubbleAB hab
    have hS : IsWeakSuperbubbleSimplified G.double ua vb.flip := by
      refine ⟨hAB', ?_⟩
      intro wγ hwγ hne_u hne_v ⟨h1, h2⟩
      -- Show `B₁' ⊆ B'` and `B₂' ⊆ B'`, so BOTH inherit `hdisj`!
      let B' := weakSuperbubbleComponent G.double ua vb.flip
      let B₁' := weakSuperbubbleComponent G.double ua wγ
      let B₂' := weakSuperbubbleComponent G.double wγ vb.flip
      -- First `wγ.1 ≠ ua.1` and `wγ.1 ≠ vb.1` (by `hdisj`!)
      have hw_ne_u : wγ.1 ≠ ua.1 := by
        intro hEq
        rcases SignedNode.eq_or_eq_flip_of_fst_eq hEq with h | h
        · exact hne_u h.symm
        · have hfl : wγ = ua.flip := by rw [← SignedNode.flip_flip wγ, ← h]
          exact hdisj ua (Or.inl rfl) (hfl ▸ hwγ)
      have hw_ne_v : wγ.1 ≠ vb.1 := by
        intro hEq
        rcases SignedNode.eq_or_eq_flip_of_fst_eq (x := wγ) (y := vb.flip) (by simpa using hEq)
          with h | h
        · exact hne_v h.symm
        · have hfl : wγ = vb.flip.flip := by rw [← SignedNode.flip_flip wγ, ← h]
          exact hdisj vb.flip (Or.inr (Or.inl rfl)) (hfl ▸ hwγ)
      -- Every `ua`–`wγ` dipath avoids `vb.flip` (else `B'` has a cycle), so `B₁'.verts ⊆ B'.verts`.
      have hB1_sub_v : ∀ z ∈ B₁'.verts, z ∈ B'.verts := by
        have hv_not_B1 : vb.flip ∉ B₁'.verts := by
          intro hv1
          rcases hv1 with h | h | ⟨p, hp, hvp⟩
          · exact hAB'.1 h.symm
          · exact hne_v h.symm
          · obtain ⟨p₁, p₂, hp₁, hp₂, hp_eq, -, -, -, -⟩ :=
              split_isDiwalk_at_mem (isDiwalk_of_isDipath hp) hvp
            obtain ⟨q, hq, hwq⟩ : ∃ q, G.double.IsDipath ua vb.flip q ∧ wγ ∈ q := by
              rcases hwγ with rfl | rfl | h
              · exact absurd rfl hne_u
              · exact absurd rfl hne_v
              · exact h
            obtain ⟨-, q₂, -, hq₂, -, -, -, -, hq₂_e⟩ :=
              split_isDiwalk_at_mem (isDiwalk_of_isDipath hq) hwq
            have hq₂_B' : IsDiwalk B'.toDigraph wγ vb.flip q₂ :=
              isDiwalk_mono hq₂ fun a b hab =>
                ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hq.2.2.2) _ (hq₂_e _ hab),
                  q, hq, hq₂_e _ hab⟩
            have hua_not_p2 : ua ∉ p₂.tail := by
              cases p₂ with
              | nil => simp [isDiwalk_iff] at hp₂
              | cons a r =>
                simp only [List.tail_cons] at hp_eq ⊢
                have hnd := hp.1
                rw [hp_eq, List.nodup_append] at hnd
                intro hr
                exact hnd.2.2 ua (head_mem_of_isDiwalk hp₁) ua hr rfl
            have hp2_B' : IsDiwalk B'.toDigraph vb.flip wγ p₂ := by
              -- Reverse-step along `p₂` into `B'` (`p₂` ends at `wγ ∈ B'.verts`, avoids `ua`)
              refine isDiwalk_mono hp₂ fun a b hab => ?_
              suffices ∀ (k : ℕ) (hk : k < p₂.length),
                  p₂[p₂.length - 1 - k]'(by omega) ∈ B'.verts ∧
                  ∀ (hk' : p₂.length - 1 - k + 1 < p₂.length),
                    B'.Adj (p₂[p₂.length - 1 - k]'(by omega))
                      (p₂[p₂.length - 1 - k + 1]'hk') by
                obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail_iff_exists_getElem.mp hab
                have hspec := (this (p₂.length - 1 - i) (by omega)).2
                have hidx : p₂.length - 1 - (p₂.length - 1 - i) = i := by omega
                simpa [hidx] using hspec (by omega)
              intro k
              induction k with
              | zero =>
                intro hk
                have hlast : p₂[p₂.length - 1]'(by omega) = wγ := by
                  have hgl := hp₂.2.1
                  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hgl
                  exact Option.some.inj hgl
                exact ⟨by simpa [hlast] using hwγ, fun hk' => by omega⟩
              | succ k ih =>
                intro hk
                have hprev := (ih (by omega)).1
                have hidx_pos : p₂.length - 1 - (k + 1) + 1 = p₂.length - 1 - k := by omega
                have hpair : (p₂[p₂.length - 1 - (k + 1)]'(by omega),
                    p₂[p₂.length - 1 - k]'(by omega)) ∈ p₂.zip p₂.tail :=
                  mem_zip_tail_iff_exists_getElem.mpr ⟨p₂.length - 1 - (k + 1), by omega, rfl,
                    by simp [hidx_pos]⟩
                have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp₂.2.2) _ hpair
                have hne_ua : p₂[p₂.length - 1 - k]'(by omega) ≠ ua := fun hEq =>
                  hua_not_p2 (hEq ▸ getElem_mem_tail (by omega) (by omega))
                have hB'_arc : B'.Adj (p₂[p₂.length - 1 - (k + 1)]'(by omega))
                    (p₂[p₂.length - 1 - k]'(by omega)) := by
                  by_contra hnot
                  exact hne_ua ((hAB'.2.2.1 _ _ hadj hnot).2 hprev)
                refine ⟨B'.left_mem hB'_arc, fun _ => ?_⟩
                simpa [hidx_pos] using hB'_arc
            have hcyc := isDiwalk_append_tail hp2_B' hq₂_B'
            have hlen : 2 ≤ (p₂ ++ q₂.tail).length := by
              cases p₂ with
              | nil => simp [isDiwalk_iff] at hp₂
              | cons a r =>
                cases r with
                | nil =>
                  have h1 := Option.some.inj hp₂.1
                  have h2 := Option.some.inj (by simpa using hp₂.2.1)
                  exact absurd (h1.symm.trans h2).symm hne_v
                | cons _ _ =>
                  rw [length_append_tail_of_isDiwalk hq₂_B']
                  have hq2_pos : 1 ≤ q₂.length := by
                    cases q₂ with
                    | nil => simp [isDiwalk_iff] at hq₂
                    | cons _ _ => simp
                  simp only [List.length_cons]
                  omega
            exact hAB'.2.2.2 vb.flip _ ⟨hcyc, hlen⟩
        rintro z (rfl | rfl | ⟨p, hp, hzp⟩)
        · exact Or.inl rfl
        · exact hwγ
        · have hv_not_p : vb.flip ∉ p := fun hv => hv_not_B1 (Or.inr (Or.inr ⟨p, hp, hv⟩))
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzp
          suffices ∀ (k : ℕ) (hk : k < p.length), p[k]'hk ∈ B'.verts from this i hi
          intro k
          induction k with
          | zero =>
            intro hk
            have h0 : p[0]'hk = ua := by
              cases p with
              | nil => simp at hk
              | cons c r => exact Option.some.inj hp.2.1
            exact h0 ▸ Or.inl rfl
          | succ k ih =>
            intro hk
            have hkB := ih (by omega)
            have hpair : (p[k]'(by omega), p[k + 1]'hk) ∈ p.zip p.tail :=
              mem_zip_tail_iff_exists_getElem.mpr ⟨k, hk, rfl, rfl⟩
            have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) _ hpair
            have hB'_arc : B'.Adj (p[k]'(by omega)) (p[k + 1]'hk) := by
              by_contra hnot
              exact hv_not_p (((hAB'.2.2.1 _ _ hadj hnot).1 hkB) ▸ List.getElem_mem (by omega))
            exact B'.right_mem hB'_arc
      have hB2_sub_v : ∀ z ∈ B₂'.verts, z ∈ B'.verts := by
        rintro z (rfl | rfl | ⟨p, hp, hzp⟩)
        · exact hwγ
        · exact Or.inr (Or.inl rfl)
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzp
          suffices ∀ (k : ℕ) (hk : k < p.length), p[k]'hk ∈ B'.verts from this i hi
          intro k
          induction k with
          | zero =>
            intro hk
            have h0 : p[0]'hk = wγ := by
              cases p with
              | nil => simp at hk
              | cons c r => exact Option.some.inj hp.2.1
            exact h0 ▸ hwγ
          | succ k ih =>
            intro hk
            have hkB := ih (by omega)
            have hpair : (p[k]'(by omega), p[k + 1]'hk) ∈ p.zip p.tail :=
              mem_zip_tail_iff_exists_getElem.mpr ⟨k, hk, rfl, rfl⟩
            have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) _ hpair
            have hne_vbf : p[k]'(by omega) ≠ vb.flip := by
              intro hEq
              have hlast : p[p.length - 1]'(by omega) = vb.flip := by
                have hgl := hp.2.2.1
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hgl
                exact Option.some.inj hgl
              have hinj := List.nodup_iff_injective_getElem.mp hp.1
              have hfin : (⟨k, by omega⟩ : Fin p.length) = ⟨p.length - 1, by omega⟩ :=
                hinj (hEq.trans hlast.symm)
              have : k = p.length - 1 := Fin.mk.inj hfin
              omega
            have hB'_arc : B'.Adj (p[k]'(by omega)) (p[k + 1]'hk) := by
              by_contra hnot
              exact hne_vbf ((hAB'.2.2.1 _ _ hadj hnot).1 hkB)
            exact B'.right_mem hB'_arc
      -- Convert `h1`, `h2` back to `IsUltrabubbleSimplifiedAB`!
      have hU1 : IsUltrabubbleSimplifiedAB G ua wγ.flip :=
        isUltrabubbleSimplifiedAB_of_double_disjoint hw_ne_u.symm
          (by simpa using h1)
          (fun z hz hzf => hdisj z (hB1_sub_v z (by simpa using hz))
            (hB1_sub_v z.flip (by simpa using hzf)))
      have hU2 : IsUltrabubbleSimplifiedAB G wγ vb :=
        isUltrabubbleSimplifiedAB_of_double_disjoint hw_ne_v h2
          (fun z hz hzf => hdisj z (hB2_sub_v z hz) (hB2_sub_v z.flip hzf))
      have hwB : wγ.1 ∈ (ultrabubbleComponent G ua vb).verts := by
        rcases hwγ with rfl | rfl | ⟨p, hp, hwp⟩
        · exact absurd rfl hne_u
        · exact absurd rfl hne_v
        · have ⟨_, hp_u⟩ := isUltrabubbleSimplifiedAB_of_double_disjoint hab.1 hAB' hdisj
          -- Actually use `hdisj` directly on `p`!
          have hpG : G.IsPath ua vb.flip p := by
            refine ⟨isDiwalk_of_isDipath hp, ?_⟩
            rw [List.nodup_iff_injective_getElem]
            intro i j hij
            by_contra hne_ij
            have hlen_m : (p.map Prod.fst).length = p.length := List.length_map _
            have hi : i.val < p.length := hlen_m ▸ i.isLt
            have hj : j.val < p.length := hlen_m ▸ j.isLt
            have hfst : (p[i.val]'hi).1 = (p[j.val]'hj).1 := by simpa using hij
            have hneq : p[i.val]'hi ≠ p[j.val]'hj := fun hEq => by
              have hinj := List.nodup_iff_injective_getElem.mp hp.1
              have hfin : (⟨i.val, hi⟩ : Fin p.length) = ⟨j.val, hj⟩ := hinj hEq
              exact hne_ij (Fin.ext (Fin.mk.inj hfin))
            have hfl : p[j.val]'hj = (p[i.val]'hi).flip := by
              rcases SignedNode.eq_or_eq_flip_of_fst_eq hfst with h | h
              · exact absurd h.symm hneq
              · exact h
            exact hdisj (p[i.val]'hi) (Or.inr (Or.inr ⟨p, hp, List.getElem_mem hi⟩))
              (hfl ▸ Or.inr (Or.inr ⟨p, hp, List.getElem_mem hj⟩))
          exact Or.inr (Or.inr ⟨p, hpG, wγ, hwp, rfl⟩)
      exact hmin wγ.1 wγ.2.flip hwB hw_ne_u hw_ne_v ⟨hU1, by simpa using hU2⟩
    exact ⟨hab.1, hS, (double_isWeakSuperbubbleSimplified_iff_flip G ua vb).mp hS⟩
  · -- (⇐) Weak superbubbles in `G.double` with `ua.1 ≠ vb.1` → ultrabubble in `G`
    rintro ⟨hne, hS, _⟩
    have hdisj := double_weakSuperbubble_disjoint_flip hne hS
    have hAB := isUltrabubbleSimplifiedAB_of_double_disjoint hne hS.1 hdisj
    refine ⟨hAB, ?_⟩
    intro w γ hwB hwu hwv ⟨h1, h2⟩
    have h1' := (isWeakSuperbubbleSimplifiedAB_double_of_ultrabubbleAB h1).1
    have h2' := (isWeakSuperbubbleSimplifiedAB_double_of_ultrabubbleAB h2).1
    -- Show `(w, γ.flip) ∈ (weakSuperbubbleComponent G.double ua vb.flip).verts`!
    have hwf_B' : (w, γ.flip) ∈ (weakSuperbubbleComponent G.double ua vb.flip).verts := by
      rcases hwB with rfl | rfl | ⟨p, hp, s, hs, hfs⟩
      · exact absurd rfl hwu
      · exact absurd rfl hwv
      · have hs_eq : s = (w, γ.flip) := by
          rcases SignedNode.eq_or_eq_flip_of_fst_eq (x := s) (y := (w, γ)) hfs with h | h
          · exfalso
            subst h
            -- `p_L` goes from `ua ∈ B₁'.verts` to `(w, γ) ∉ B₁'.verts`, so exits `B₁'` at
            -- `(w, γ.flip)`, repeating `w` on simple bidirected path `p`!
            have hdisj1 := (isWeakSuperbubbleSimplifiedAB_double_of_ultrabubbleAB h1).2
            have hwg_not_B1' : (w, γ) ∉
                (weakSuperbubbleComponent G.double ua (w, γ.flip)).verts :=
              fun hmem => hdisj1 (w, γ.flip) (Or.inr (Or.inl rfl)) (by simpa using hmem)
            obtain ⟨p₁, -, hp₁, -, -, hp₁_v, -, -, -⟩ :=
              split_isDiwalk_at_mem (G := G.double) hp.1 hs
            obtain ⟨a, b, hab, ha, hb⟩ :=
              exists_crossing_arc_out (weakSuperbubbleComponent G.double ua (w, γ.flip)).verts
                hp₁ (Or.inl rfl) hwg_not_B1'
            have hnot1 : ¬(weakSuperbubbleComponent G.double ua (w, γ.flip)).Adj a b :=
              fun h => hb ((weakSuperbubbleComponent G.double ua (w, γ.flip)).right_mem h)
            have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp₁.2.2) (a, b) hab
            have haw : a = (w, γ.flip) := (h1'.2.2.1 a b hadj hnot1).1 ha
            have hmem1 : (w, γ.flip) ∈ p := haw ▸ hp₁_v a (mem_of_mem_zip_tail hab).1
            -- Both `(w, γ)` and `(w, γ.flip)` lie in `p`, contradicting `(p.map Prod.fst).Nodup`!
            obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hs
            obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hmem1
            have hlen_m : (p.map Prod.fst).length = p.length := List.length_map _
            have hinj := List.nodup_iff_injective_getElem.mp hp.2
            have hfin : (⟨i, hlen_m.symm ▸ hi⟩ : Fin (p.map Prod.fst).length) =
                ⟨j, hlen_m.symm ▸ hj⟩ := hinj (by simp [hpi, hpj])
            have hij : i = j := Fin.mk.inj hfin
            subst hij
            have hEq : (w, γ) = (w, γ.flip) := hpi.symm.trans hpj
            exact SignedNode.ne_flip (w, γ) hEq
          · rw [← SignedNode.flip_flip s, ← h]; rfl
        exact Or.inr (Or.inr ⟨p, isDipath_double_of_isPath hp, hs_eq ▸ hs⟩)
    have hne1 : (w, γ.flip) ≠ ua := fun h => hwu (congrArg Prod.fst h)
    have hne2 : (w, γ.flip) ≠ vb.flip := fun h => hwv (by simpa using congrArg Prod.fst h)
    exact hS.2 (w, γ.flip) hwf_B' hne1 hne2 ⟨by simpa using h1', h2'⟩

/-- Convenience single-sided corollary of `thm:equivalence` (using skew-symmetry). -/
theorem isUltrabubbleSimplified_iff_double_weakSuperbubble_single (G : BidirectedGraph V)
    (ua vb : SignedNode V) :
    IsUltrabubbleSimplified G ua vb ↔
      ua.1 ≠ vb.1 ∧ IsWeakSuperbubbleSimplified G.double ua vb.flip := by
  rw [isUltrabubbleSimplified_iff_double_weakSuperbubble]
  exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, h2, (double_isWeakSuperbubbleSimplified_iff_flip G ua vb).mp h2⟩⟩

/-- **Theorem (`thm:equivalence`, original definitions, `main.tex:695-699`):** On any finite
bidirected graph `G`, `{ua, vb}` is an ultrabubble by Paten–Sena (`def:ultrabubble-complex`) iff
`ua.1 ≠ vb.1` and both `(ua, vb.flip)` and `(vb, ua.flip)` are weak superbubbles by Gärtner et al.
(`def:superbubble-original`) in `G.double`. -/
theorem isUltrabubbleComplex_iff_double_weakSuperbubbleOriginal [Finite V]
    (G : BidirectedGraph V) (ua vb : SignedNode V) :
    IsUltrabubbleComplex G ua vb ↔
      ua.1 ≠ vb.1 ∧
      IsWeakSuperbubbleOriginal G.double ua vb.flip ∧
      IsWeakSuperbubbleOriginal G.double vb ua.flip := by
  rw [isUltrabubbleComplex_iff_isUltrabubbleSimplified,
    isUltrabubbleSimplified_iff_double_weakSuperbubble,
    (isWeakSuperbubbleOriginal_iff_complex G.double ua vb.flip).1,
    (isWeakSuperbubbleOriginal_iff_complex G.double vb ua.flip).1,
    (isWeakSuperbubbleComplex_iff_simplified G.double ua vb.flip).1,
    (isWeakSuperbubbleComplex_iff_simplified G.double vb ua.flip).1]

/-! ### Filtering and translation bijection (`main.tex:713-718`) -/

/-- Canonical (filtered) weak superbubble pairs in `G.double` on `Fin n`: keep `(x, y)` iff
`x.1 < y.1` (dropping self-vertex pairs `x.1 = y.1` and reversed duplicates `x.1 > y.1`),
matching `main.tex:715-716`. -/
@[expose] def IsFilteredWeakSuperbubble {n : ℕ} (G : BidirectedGraph (Fin n))
    (x y : SignedNode (Fin n)) : Prop :=
  x.1 < y.1 ∧ IsWeakSuperbubbleSimplified G.double x y

theorem isFilteredWeakSuperbubble_iff {n : ℕ} (G : BidirectedGraph (Fin n))
    (x y : SignedNode (Fin n)) :
    IsFilteredWeakSuperbubble G x y ↔ x.1 < y.1 ∧ IsWeakSuperbubbleSimplified G.double x y :=
  Iff.rfl

/-- Unordered ultrabubble predicate on `Sym2 (SignedNode V)`. -/
@[expose] def IsUltrabubblePair (G : BidirectedGraph V) (e : Sym2 (SignedNode V)) : Prop :=
  ∃ x y : SignedNode V, e = s(x, y) ∧ IsUltrabubbleSimplified G x y

/-- **Filtering and translation bijection (`main.tex:715-718`):**
On `Fin n`, filtering weak superbubbles `(x, y)` of `G.double` by `x.1 < y.1` and translating
`(x, y) ↦ s(x, y.flip)` yields a 1-to-1 correspondence with the set of all ultrabubbles of `G`. -/
theorem ultrabubblePair_iff_exists_unique_filtered_weakSuperbubble {n : ℕ}
    (G : BidirectedGraph (Fin n)) (e : Sym2 (SignedNode (Fin n))) :
    IsUltrabubblePair G e ↔
      ∃! p : SignedNode (Fin n) × SignedNode (Fin n),
        IsFilteredWeakSuperbubble G p.1 p.2 ∧ s(p.1, p.2.flip) = e := by
  constructor
  · rintro ⟨x, y, rfl, hU⟩
    have hne : x.1 ≠ y.1 := hU.1.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(x, y.flip), ⟨⟨hlt,
        ((isUltrabubbleSimplified_iff_double_weakSuperbubble G x y).mp hU).2.1⟩,
        by simp⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨⟨hab_lt, _⟩, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · have hby : b = y.flip := by rw [← SignedNode.flip_flip b, hb]
        exact Prod.ext rfl hby
      · have hax : b.1 = x.1 := by simpa using congrArg Prod.fst hb
        exact absurd (hax ▸ hab_lt) (lt_asymm hlt)
    · refine ⟨(y, x.flip), ⟨⟨hgt,
        ((isUltrabubbleSimplified_iff_double_weakSuperbubble G x y).mp hU).2.2⟩,
        by simp [Sym2.eq_swap]⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨⟨hab_lt, _⟩, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · have hby : b.1 = y.1 := by simpa using congrArg Prod.fst hb
        exact absurd (hby ▸ hab_lt) (lt_asymm hgt)
      · have hbx : b = x.flip := by rw [← SignedNode.flip_flip b, hb]
        exact Prod.ext rfl hbx
  · rintro ⟨⟨x, y⟩, ⟨⟨hlt, hW⟩, rfl⟩, -⟩
    refine ⟨x, y.flip, rfl, ?_⟩
    rw [isUltrabubbleSimplified_iff_double_weakSuperbubble_single]
    exact ⟨ne_of_lt (by simpa using hlt), by simpa using hW⟩

end Equivalence

end Papers.arxiv_2605_13074
