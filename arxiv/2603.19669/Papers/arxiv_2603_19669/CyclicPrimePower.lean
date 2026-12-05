module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2603_19669.Defs

/-!
# Structural Properties of POE Graphs of Cyclic $p$-Power Groups

Formalizes the structural results of Section 4 of `arXiv:2603.19669` on
`poeAddGraph (ZMod (p ^ n))` (`p` odd prime, `1 ≤ n`, `2 ≤ n` for disconnection and structural
decomposition); spectral factorizations and the `ZMod 25` witness appear in
`Papers.arxiv_2603_19669.CyclicPrimePowerSpectrum`.

- **Distances & orders**:
  `poeAddGraph_dist_neg_of_isAddPGroup`, `poeAddGraph_dist_neg_zmod_prime_pow`,
  `poeAddGraph_reachable_neg_zmod_prime_pow`, `addOrderOf_eq_of_poeAddGraph_adj_zmod_prime_pow`,
  `addOrderOf_eq_of_poeAddGraph_reachable`. In `\label{distance-lemma}`
  (`POE_GROUP_WISE.tex:813–822`), the tacit `x ≠ 0` guard (used in the source proof at line 826)
  is explicit, and the source's `y₁ ≠ y₂` hypothesis (which fails in `ℤ_{3^n}`) is intentionally
  dropped so the result covers `p = 3`.
- **Prime-order component & degrees**: `poeAddGraph_zmod_prime_connected`,
  `poeAddGraph_zmod_prime_degree`,
  `not_connected_poeAddGraph_zmod_prime_pow`, `zeroComponentIsoPoeAddGraphZModPrime`,
  `card_zeroComponent_poeAddGraph_zmod_prime_pow`, `poeAddGraph_zmod_prime_pow_degree_of_pow`.
- **Higher-order components & structure**:
  `poeAddGraph_higherComponent_cliqueFree_three`, `poeAddGraph_adj_neg_of_adj_of_ne` (with the
  tacit `y₁ ≠ y₂` guard from `\label{adjacency-lemma}`, `POE_GROUP_WISE.tex:886–889`, explicit),
  `poeAddGraph_higherComponent_isBipartite`, `kppMinusMatching`,
  `higherComponentIsoKppMinusMatching`, `kppMinusMatchingIsoCrownGraph`,
  `higherComponentIsoCrownGraph` (bridging the higher component to canonical
  `SimpleGraph.crownGraph p` from `PaperLib.Combinatorics.WeightedSpectrum.Graphs`),
  `structure_theorem_poeAddGraph_zmod_prime_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19669

open SimpleGraph

/-! ### 1. Odd $p$-Group Helpers, Distances, and Element Orders -/

section OddPGroupHelpers

private lemma isAddPGroup_zmod_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    IsAddPGroup p (ZMod (p ^ n)) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  exact IsAddPGroup.of_card (Nat.card_zmod (p ^ n))

private lemma two_nsmul_eq_zero_iff_of_isAddPGroup {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hp2 : 2 < p) (hA : IsAddPGroup p A) (x : A) :
    2 • x = 0 ↔ x = 0 := by
  refine ⟨fun h2 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hA.exists_addOrderOf_eq_pow x
  have hdvd : p ^ k ∣ 2 := hk ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hk)
  · have := Nat.le_of_dvd (by decide) ((dvd_pow_self p hpos.ne').trans hdvd); omega

private lemma p_nsmul_two_nsmul_eq_zero_iff {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hp2 : 2 < p) (hA : IsAddPGroup p A) (x : A) :
    p • (2 • x) = 0 ↔ p • x = 0 := by
  rw [nsmul_left_comm]; exact two_nsmul_eq_zero_iff_of_isAddPGroup hp hp2 hA (p • x)

private lemma addOrderOf_eq_prime_of_nsmul_eq_zero {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) {x : A} (hx0 : x ≠ 0) (hpx : p • x = 0) : addOrderOf x = p := by
  rcases hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpx) with h1 | hp'
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hx0
  · exact hp'

private lemma natPrime_addOrderOf_iff_eq_of_isAddPGroup {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hA : IsAddPGroup p A) (z : A) :
    Nat.Prime (addOrderOf z) ↔ addOrderOf z = p := by
  refine ⟨fun hq ↦ ?_, fun h ↦ h ▸ hp⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hA.exists_addOrderOf_eq_pow z
  rw [hk] at hq ⊢
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp only [pow_zero] at hq; exact absurd hq Nat.not_prime_one
  · exact (hq.eq_one_or_self_of_dvd p (dvd_pow_self p hpos.ne')).resolve_left hp.ne_one |>.symm

private lemma poeAddGraph_adj_iff_isAddPGroup {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hA : IsAddPGroup p A) (x y : A) :
    (poeAddGraph A).Adj x y ↔ x ≠ y ∧ addOrderOf (x + y) = p := by
  rw [poeAddGraph_adj, natPrime_addOrderOf_iff_eq_of_isAddPGroup hp hA]

private lemma p_nsmul_eq_zero_of_adj_of_isAddPGroup {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hA : IsAddPGroup p A) {x y : A} (hadj : (poeAddGraph A).Adj x y) :
    p • (x + y) = 0 := by
  rw [poeAddGraph_adj_iff_isAddPGroup hp hA] at hadj
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hadj.2])

private lemma p_nsmul_eq_zero_iff_of_adj {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hA : IsAddPGroup p A) {x y : A} (hadj : (poeAddGraph A).Adj x y) :
    p • x = 0 ↔ p • y = 0 := by
  have hxy := p_nsmul_eq_zero_of_adj_of_isAddPGroup hp hA hadj
  rw [smul_add] at hxy
  exact ⟨fun hx ↦ by simpa [hx] using hxy, fun hy ↦ by simpa [hy] using hxy⟩

private lemma p_nsmul_eq_zero_iff_of_reachable {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hA : IsAddPGroup p A) {x y : A} (hr : (poeAddGraph A).Reachable x y) :
    p • x = 0 ↔ p • y = 0 := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (p_nsmul_eq_zero_iff_of_adj hp hA hadj).trans ih

private lemma p_nsmul_ne_zero_of_ne_zeroComponent {p n : ℕ} (hp : p.Prime)
    {c : (poeAddGraph (ZMod (p ^ n))).ConnectedComponent}
    (hc : c ≠ (poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0)
    {x : ZMod (p ^ n)} (hx : x ∈ c.supp) : p • x ≠ 0 := fun hpx ↦ hc <| by
  rw [ConnectedComponent.mem_supp_iff] at hx
  rw [← hx]
  rcases eq_or_ne x 0 with rfl | hx0
  · rfl
  · refine ConnectedComponent.sound (Adj.reachable ?_).symm
    rw [poeAddGraph_adj_zero_iff, addOrderOf_eq_prime_of_nsmul_eq_zero hp hx0 hpx]; exact hp

end OddPGroupHelpers

section DistanceAndSameOrder

/-- Distance between `x` and `-x` in `poeAddGraph A` for an additive abelian `p`-group (`p > 2`)
having prime-order elements `y₁, y₂` with `y₁ + y₂ ≠ 0`: `2` when `addOrderOf x = p`, and `3`
otherwise (for `x ≠ 0`). -/
theorem poeAddGraph_dist_neg_of_isAddPGroup {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hp2 : 2 < p) (hA : IsAddPGroup p A) {y₁ y₂ : A}
    (hy₁ : addOrderOf y₁ = p) (hy₂ : addOrderOf y₂ = p) (hy₁₂ : y₁ + y₂ ≠ 0)
    {x : A} (hx0 : x ≠ 0) :
    (poeAddGraph A).dist x (-x) = if addOrderOf x = p then 2 else 3 := by
  have hxne : x ≠ -x := fun h ↦ hx0 ((two_nsmul_eq_zero_iff_of_isAddPGroup hp hp2 hA x).mp
    (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h))
  have hnadj : ¬ (poeAddGraph A).Adj x (-x) := fun h ↦ by
    rw [poeAddGraph_adj, add_neg_cancel, addOrderOf_zero] at h; exact Nat.not_prime_one h.2
  split_ifs with hxp
  · have h1 : (poeAddGraph A).Adj x 0 := by rw [poeAddGraph_adj, add_zero, hxp]; exact ⟨hx0, hp⟩
    have h2 : (poeAddGraph A).Adj 0 (-x) := by
      rw [poeAddGraph_adj_zero_iff, addOrderOf_neg, hxp]; exact hp
    let w : (poeAddGraph A).Walk x (-x) := Walk.cons h1 (Walk.cons h2 Walk.nil)
    have hle := (poeAddGraph A).dist_le w
    have hgt := w.reachable.one_lt_dist_of_ne_of_not_adj hxne hnadj
    have hlen : w.length = 2 := rfl
    omega
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := hA.exists_addOrderOf_eq_pow x
    have hk2 : 2 ≤ k := by
      by_contra hklt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with rfl | rfl
      · exact hx0 (AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hk))
      · exact hxp (by simpa using hk)
    have h2x_ne : ∀ z : A, p • z = 0 → 2 • x ≠ z := fun z hz heq ↦ by
      have hpx := (p_nsmul_two_nsmul_eq_zero_iff hp hp2 hA x).mp (heq ▸ hz)
      have hdvd : p ^ k ∣ p ^ 1 := by simpa [hk] using addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpx
      have hkle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd; omega
    have hpy₁ : p • y₁ = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hy₁])
    have hpy₂ : p • y₂ = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hy₂])
    have hadj1 : (poeAddGraph A).Adj x (-x + y₁) := by
      rw [poeAddGraph_adj_iff_isAddPGroup hp hA]
      refine ⟨fun h ↦ h2x_ne y₁ hpy₁ ?_, by rw [show x + (-x + y₁) = y₁ by abel, hy₁]⟩
      rw [two_nsmul, show x + x = x + (-x + y₁) from congrArg (x + ·) h]; abel
    have hadj2 : (poeAddGraph A).Adj (-x + y₁) (x + y₂) := by
      rw [poeAddGraph_adj_iff_isAddPGroup hp hA]
      refine ⟨fun h ↦ h2x_ne (y₁ - y₂) (by rw [smul_sub, hpy₁, hpy₂, sub_zero]) ?_, ?_⟩
      · rw [two_nsmul, show x + x = (x + y₂) - (-x + y₁) + (y₁ - y₂) by abel, ← h, sub_self,
          zero_add]
      · rw [show (-x + y₁) + (x + y₂) = y₁ + y₂ by abel]
        exact addOrderOf_eq_prime_of_nsmul_eq_zero hp hy₁₂
          (by rw [smul_add, hpy₁, hpy₂, add_zero])
    have hadj3 : (poeAddGraph A).Adj (x + y₂) (-x) := by
      rw [poeAddGraph_adj_iff_isAddPGroup hp hA]
      refine ⟨fun h ↦ h2x_ne (-y₂) (by rw [smul_neg, hpy₂, neg_zero]) ?_,
        by rw [show (x + y₂) + (-x) = y₂ by abel, hy₂]⟩
      rw [two_nsmul, show x + x = x - (-x) by abel, ← h]; abel
    let w : (poeAddGraph A).Walk x (-x) :=
      Walk.cons hadj1 (Walk.cons hadj2 (Walk.cons hadj3 Walk.nil))
    have hle := (poeAddGraph A).dist_le w
    have hgt := w.reachable.one_lt_dist_of_ne_of_not_adj hxne hnadj
    have hlen : w.length = 3 := rfl
    have hne2 : (poeAddGraph A).dist x (-x) ≠ 2 := by
      intro hd2
      obtain ⟨q, hq⟩ := w.reachable.exists_walk_length_eq_dist
      suffices ∀ {z : A} (q : (poeAddGraph A).Walk x z), z = -x → q.length = 2 → False from
        this q rfl (hq.trans hd2)
      intro z q hz hq2
      cases q with
      | nil => simp at hq2
      | @cons _ y _ hxy q1 => cases q1 with
        | nil => simp at hq2
        | @cons _ u _ hyu q2 => cases q2 with
          | cons _ _ => simp at hq2
          | nil =>
            subst hz
            have h1 := p_nsmul_eq_zero_of_adj_of_isAddPGroup hp hA hxy
            have h2 := p_nsmul_eq_zero_of_adj_of_isAddPGroup hp hA hyu
            have hpy := (p_nsmul_two_nsmul_eq_zero_iff hp hp2 hA y).mp (by
              rw [show 2 • y = (x + y) + (y + -x) by rw [two_nsmul]; abel, smul_add, h1, h2,
                add_zero])
            have hy0 : y ≠ 0 := fun h ↦ by
              subst h; rw [poeAddGraph_adj_iff_isAddPGroup hp hA, add_zero] at hxy
              exact hxp hxy.2
            have hy_ord := addOrderOf_eq_prime_of_nsmul_eq_zero hp hy0 hpy
            have hlcm := addOrderOf_add_eq_lcm_of_prime_pow_ne (AddCommute.all x y) hp hk
              (by simpa using hy_ord) (by omega : k ≠ 1)
            rw [poeAddGraph_adj_iff_isAddPGroup hp hA] at hxy
            rw [hxy.2, hk, hy_ord, Nat.lcm_eq_left (dvd_pow_self p (by omega))] at hlcm
            have hpow : p ^ 1 = p ^ k := (pow_one p).trans hlcm
            have h1k := Nat.pow_right_injective hp.two_le hpow
            omega
    omega

/-- In an additive abelian `p`-group (`p > 2`) with prime-order elements `y₁, y₂` satisfying
`y₁ + y₂ ≠ 0`, every element `x` is reachable from `-x` in `poeAddGraph A`. -/
theorem poeAddGraph_reachable_neg_of_isAddPGroup {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hp2 : 2 < p) (hA : IsAddPGroup p A) {y₁ y₂ : A}
    (hy₁ : addOrderOf y₁ = p) (hy₂ : addOrderOf y₂ = p) (hy₁₂ : y₁ + y₂ ≠ 0) (x : A) :
    (poeAddGraph A).Reachable x (-x) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hd := poeAddGraph_dist_neg_of_isAddPGroup hp hp2 hA hy₁ hy₂ hy₁₂ hx0
    refine Reachable.of_dist_ne_zero ?_; rw [hd]; split_ifs <;> omega

private lemma addOrderOf_primeOrderGen {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    addOrderOf ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = p := by
  rw [ZMod.addOrderOf_coe _ (pow_ne_zero n hp.ne_zero),
    Nat.gcd_eq_right (Nat.pow_dvd_pow p (Nat.sub_le n 1)),
    show p ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn],
    Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]

private lemma two_mul_primeOrderGen_ne_zero {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : 1 ≤ n) :
    ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) + ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := by
    rw [← addOrderOf_primeOrderGen hp hn]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rwa [two_nsmul])
  have := Nat.le_of_dvd (by decide) hdvd; omega

/-- Specialization of the inverse-distance lemma to `ZMod (p ^ n)` (`p` odd prime, `1 ≤ n`):
for any `x ≠ 0`, `dist x (-x) = 2` if `addOrderOf x = p`, and `3` otherwise. -/
theorem poeAddGraph_dist_neg_zmod_prime_pow {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) {x : ZMod (p ^ n)} (hx0 : x ≠ 0) :
    (poeAddGraph (ZMod (p ^ n))).dist x (-x) = if addOrderOf x = p then 2 else 3 :=
  poeAddGraph_dist_neg_of_isAddPGroup hp hp2 (isAddPGroup_zmod_prime_pow hp n)
    (addOrderOf_primeOrderGen hp hn) (addOrderOf_primeOrderGen hp hn)
    (two_mul_primeOrderGen_ne_zero hp hp2 hn) hx0

/-- Every `x : ZMod (p ^ n)` (`p` odd prime, `1 ≤ n`) lies in the same connected component of
`poeAddGraph (ZMod (p ^ n))` as `-x`. -/
theorem poeAddGraph_reachable_neg_zmod_prime_pow {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) (x : ZMod (p ^ n)) :
    (poeAddGraph (ZMod (p ^ n))).Reachable x (-x) :=
  poeAddGraph_reachable_neg_of_isAddPGroup hp hp2 (isAddPGroup_zmod_prime_pow hp n)
    (addOrderOf_primeOrderGen hp hn) (addOrderOf_primeOrderGen hp hn)
    (two_mul_primeOrderGen_ne_zero hp hp2 hn) x

/-- In `poeAddGraph (ZMod (p ^ n))`, adjacent nonzero vertices have equal additive order. -/
theorem addOrderOf_eq_of_poeAddGraph_adj_zmod_prime_pow {p n : ℕ} (hp : p.Prime)
    {x y : ZMod (p ^ n)} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hadj : (poeAddGraph (ZMod (p ^ n))).Adj x y) : addOrderOf x = addOrderOf y :=
  addOrderOf_eq_of_poeAddGraph_adj_of_isAddPGroup hp
    (isAddPGroup_zmod_prime_pow hp n) hx0 hy0 hadj

/-- In an additive abelian `p`-group, any two nonzero vertices in the same connected component of
`poeAddGraph A` have equal additive order. -/
theorem addOrderOf_eq_of_poeAddGraph_reachable {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hA : IsAddPGroup p A) {x y : A} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hr : (poeAddGraph A).Reachable x y) : addOrderOf x = addOrderOf y := by
  by_cases hpx : p • x = 0
  · have hpy := (p_nsmul_eq_zero_iff_of_reachable hp hA hr).mp hpx
    rw [addOrderOf_eq_prime_of_nsmul_eq_zero hp hx0 hpx,
      addOrderOf_eq_prime_of_nsmul_eq_zero hp hy0 hpy]
  · suffices ∀ {a b : A} (w : (poeAddGraph A).Walk a b),
        p • a ≠ 0 → a ≠ 0 → b ≠ 0 → addOrderOf a = addOrderOf b from
      this hr.some hpx hx0 hy0
    intro a b w
    induction w with
    | nil => intros; rfl
    | @cons u v z hadj q ih =>
      intro hpu hu0 hz0
      have hpv : p • v ≠ 0 := fun hv ↦ hpu ((p_nsmul_eq_zero_iff_of_adj hp hA hadj).mpr hv)
      have hv0 : v ≠ 0 := fun hv ↦ hpv (by rw [hv, smul_zero])
      exact (addOrderOf_eq_of_poeAddGraph_adj_of_isAddPGroup hp hA hu0 hv0 hadj).trans
        (ih hpv hv0 hz0)

end DistanceAndSameOrder

/-! ### 2. `poeAddGraph (ZMod p)` Degrees, Disconnectedness, and Zero Component -/

section PrimeAndConnected

/-- Adjacency in `poeAddGraph (ZMod p)` for prime `p`: `x ~ y` iff `x ≠ y` and `x + y ≠ 0`. -/
theorem poeAddGraph_zmod_prime_adj {p : ℕ} (hp : p.Prime) (x y : ZMod p) :
    (poeAddGraph (ZMod p)).Adj x y ↔ x ≠ y ∧ x + y ≠ 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [poeAddGraph_adj]
  refine and_congr_right fun _ ↦ ⟨fun h hz ↦ ?_, fun hz ↦ ?_⟩
  · rw [hz, addOrderOf_zero] at h; exact Nat.not_prime_one h
  · rw [addOrderOf_eq_prime_of_nsmul_eq_zero hp hz
      (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])]
    exact hp

/-- For any prime `p`, `poeAddGraph (ZMod p)` is connected. -/
theorem poeAddGraph_zmod_prime_connected {p : ℕ} (hp : p.Prime) :
    (poeAddGraph (ZMod p)).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  have h0 : ∀ z : ZMod p, (poeAddGraph (ZMod p)).Reachable 0 z := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · exact Reachable.refl 0
    · exact Adj.reachable ((poeAddGraph_zmod_prime_adj hp 0 z).mpr ⟨hz.symm, by simpa using hz⟩)
  exact (h0 x).symm.trans (h0 y)

/-- In `poeAddGraph (ZMod p)` (`p` prime), the identity `0` has degree `p - 1`. -/
theorem poeAddGraph_zmod_prime_degree_zero {p : ℕ} (hp : p.Prime) [NeZero p]
    [DecidableRel (poeAddGraph (ZMod p)).Adj] :
    (poeAddGraph (ZMod p)).degree 0 = p - 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hnf : (poeAddGraph (ZMod p)).neighborFinset 0 = Finset.univ.erase 0 := by
    ext v; simp only [mem_neighborFinset, poeAddGraph_zmod_prime_adj hp, Finset.mem_erase,
      Finset.mem_univ, and_true, zero_add]
    exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, h⟩⟩
  rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- In `poeAddGraph (ZMod p)` (`p` odd prime), every nonzero vertex `v` has degree `p - 2`. -/
theorem poeAddGraph_zmod_prime_degree_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) [NeZero p]
    [DecidableRel (poeAddGraph (ZMod p)).Adj] {v : ZMod p} (hv : v ≠ 0) :
    (poeAddGraph (ZMod p)).degree v = p - 2 := by
  have hA : IsAddPGroup p (ZMod p) :=
    IsAddPGroup.of_card ((Nat.card_zmod p).trans (pow_one p).symm)
  have hvneg : v ≠ -v := fun h ↦ hv ((two_nsmul_eq_zero_iff_of_isAddPGroup hp hp2 hA v).mp
    (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h))
  rw [← card_neighborFinset_eq_degree]
  have hnf : (poeAddGraph (ZMod p)).neighborFinset v = (Finset.univ.erase v).erase (-v) := by
    ext w; simp only [mem_neighborFinset, poeAddGraph_zmod_prime_adj hp, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun heq ↦ h2 (by rw [heq, add_neg_cancel]), h1.symm⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h2.symm, fun heq ↦ h1 (eq_neg_of_add_eq_zero_right heq)⟩⟩
  rw [hnf, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvneg.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, Nat.sub_sub]

/-- Vertex degrees in `poeAddGraph (ZMod p)` for an odd prime `p`: `p - 1` at `0` and `p - 2`
elsewhere. -/
theorem poeAddGraph_zmod_prime_degree {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) [NeZero p]
    [DecidableRel (poeAddGraph (ZMod p)).Adj] (v : ZMod p) :
    (poeAddGraph (ZMod p)).degree v = if v = 0 then p - 1 else p - 2 := by
  split_ifs with hv
  · subst hv; exact poeAddGraph_zmod_prime_degree_zero hp
  · exact poeAddGraph_zmod_prime_degree_ne_zero hp hp2 hv

/-- For any prime `p` and `n ≥ 2`, `poeAddGraph (ZMod (p ^ n))` is disconnected. -/
theorem not_connected_poeAddGraph_zmod_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    ¬ (poeAddGraph (ZMod (p ^ n))).Connected := by
  intro hconn
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have h10 : p • (1 : ZMod (p ^ n)) = 0 :=
    (p_nsmul_eq_zero_iff_of_reachable hp (isAddPGroup_zmod_prime_pow hp n)
      (hconn 0 1)).mp (smul_zero p)
  have hord : addOrderOf (1 : ZMod (p ^ n)) = p ^ n := by simp
  have hdvd : p ^ n ∣ p ^ 1 := by simpa [hord] using addOrderOf_dvd_iff_nsmul_eq_zero.mpr h10
  have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd; omega

private def primeSubgroupMap {p n : ℕ} (a : ZMod p) : ZMod (p ^ n) :=
  a.val • ((p ^ (n - 1) : ℕ) : ZMod (p ^ n))

private lemma p_nsmul_primeOrderGen {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    p • ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [addOrderOf_primeOrderGen hp hn])

private lemma p_nsmul_primeSubgroupMap {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (a : ZMod p) :
    p • primeSubgroupMap (p := p) (n := n) a = 0 := by
  dsimp [primeSubgroupMap]; rw [nsmul_left_comm, p_nsmul_primeOrderGen hp hn, smul_zero]

private lemma primeSubgroupMap_add {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (a b : ZMod p) :
    primeSubgroupMap (n := n) (a + b) = primeSubgroupMap a + primeSubgroupMap b := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let g : ZMod (p ^ n) := ((p ^ (n - 1) : ℕ) : ZMod (p ^ n))
  have hpg : p • g = 0 := p_nsmul_primeOrderGen hp hn
  dsimp [primeSubgroupMap]
  calc (a + b).val • g = ((a.val + b.val) % p) • g := by rw [ZMod.val_add]
    _ = (p * ((a.val + b.val) / p)) • g + ((a.val + b.val) % p) • g := by
        rw [mul_comm p _, mul_nsmul', hpg, smul_zero, zero_add]
    _ = (p * ((a.val + b.val) / p) + (a.val + b.val) % p) • g := (add_nsmul _ _ _).symm
    _ = (a.val + b.val) • g := by rw [Nat.div_add_mod]
    _ = a.val • g + b.val • g := add_nsmul _ _ _

private lemma primeSubgroupMap_sub {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (a b : ZMod p) :
    primeSubgroupMap (n := n) (a - b) = primeSubgroupMap a - primeSubgroupMap b :=
  eq_sub_of_add_eq (by rw [← primeSubgroupMap_add hp hn, sub_add_cancel])

private lemma primeSubgroupMap_injective {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Function.Injective (primeSubgroupMap (p := p) (n := n)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro a b hab
  have hsub : (a - b).val • ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = 0 := by
    change primeSubgroupMap (p := p) (n := n) (a - b) = 0
    rw [primeSubgroupMap_sub hp hn, hab, sub_self]
  have hdvd : p ∣ (a - b).val := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_primeOrderGen hp hn] at hsub
    exact hsub
  exact sub_eq_zero.mp
    ((ZMod.val_eq_zero (a - b)).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)))

private lemma p_nsmul_eq_zero_iff_exists_primeSubgroupMap {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (z : ZMod (p ^ n)) :
    p • z = 0 ↔ ∃ a : ZMod p, primeSubgroupMap (p := p) (n := n) a = z := by
  refine ⟨fun hz ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ p_nsmul_primeSubgroupMap hp hn a⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hpn_eq : p ^ n = p * p ^ (n - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  have hdvd_mul : p * p ^ (n - 1) ∣ p * z.val := hpn_eq ▸
    (ZMod.natCast_eq_zero_iff (p * z.val) (p ^ n)).mp (by simpa [nsmul_eq_mul] using hz)
  have hdvd : p ^ (n - 1) ∣ z.val := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd_mul
  have hlt : z.val / p ^ (n - 1) < p := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← hpn_eq]; exact ZMod.val_lt z
  refine ⟨((z.val / p ^ (n - 1) : ℕ) : ZMod p), ?_⟩
  dsimp [primeSubgroupMap]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, nsmul_eq_mul, ← Nat.cast_mul,
    Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]

/-- The connected component of `0` in `poeAddGraph (ZMod (p ^ n))` (`p` prime, `1 ≤ n`) is
isomorphic to `poeAddGraph (ZMod p)`. -/
noncomputable def zeroComponentIsoPoeAddGraphZModPrime {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ((poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0).toSimpleGraph ≃g
      poeAddGraph (ZMod p) := by
  let S : Set (ZMod (p ^ n)) := {z : ZMod (p ^ n) | p • z = 0}
  have hz0 : (0 : ZMod (p ^ n)) ∈ S := smul_zero p
  have : Nonempty S := ⟨⟨0, hz0⟩⟩
  have hconn : ((poeAddGraph (ZMod (p ^ n))).induce S).Connected := by
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    have h0 : ∀ w : S, ((poeAddGraph (ZMod (p ^ n))).induce S).Reachable ⟨0, hz0⟩ w :=
      fun ⟨w, hw⟩ ↦ by
        rcases eq_or_ne w 0 with rfl | hw0
        · exact Reachable.refl _
        · refine Adj.reachable ?_; change (poeAddGraph (ZMod (p ^ n))).Adj 0 w
          rw [poeAddGraph_adj_zero_iff, addOrderOf_eq_prime_of_nsmul_eq_zero hp hw0 hw]; exact hp
    exact (h0 ⟨u, hu⟩).symm.trans (h0 ⟨v, hv⟩)
  have hclosed : ∀ ⦃u v : ZMod (p ^ n)⦄, u ∈ S → (poeAddGraph (ZMod (p ^ n))).Adj u v → v ∈ S :=
    fun _ _ hu hadj ↦ (p_nsmul_eq_zero_iff_of_adj hp (isAddPGroup_zmod_prime_pow hp n) hadj).mp hu
  have e1 := connectedComponentToSimpleGraphIsoOfClosed hconn hclosed hz0
  let fwd : ZMod p → S := fun a ↦ ⟨primeSubgroupMap a, p_nsmul_primeSubgroupMap hp hn a⟩
  have hbij : Function.Bijective fwd :=
    ⟨fun _ _ h ↦ primeSubgroupMap_injective hp hn (congrArg Subtype.val h), fun ⟨z, hz⟩ ↦ by
      obtain ⟨a, ha⟩ := (p_nsmul_eq_zero_iff_exists_primeSubgroupMap hp hn z).mp hz
      exact ⟨a, Subtype.ext ha⟩⟩
  let e2 : poeAddGraph (ZMod p) ≃g (poeAddGraph (ZMod (p ^ n))).induce S :=
    { toEquiv := Equiv.ofBijective fwd hbij
      map_rel_iff' := fun {a b} ↦ by
        change (poeAddGraph (ZMod (p ^ n))).Adj (primeSubgroupMap a) (primeSubgroupMap b) ↔
          (poeAddGraph (ZMod p)).Adj a b
        rw [poeAddGraph_zmod_prime_adj hp,
          poeAddGraph_adj_iff_isAddPGroup hp (isAddPGroup_zmod_prime_pow hp n)]
        refine and_congr ((primeSubgroupMap_injective hp hn).ne_iff (x := a) (y := b)) ?_
        rw [← primeSubgroupMap_add hp hn]
        refine ⟨fun hord h0 ↦ ?_, fun hadd ↦ addOrderOf_eq_prime_of_nsmul_eq_zero hp
          (fun h0 ↦ hadd (primeSubgroupMap_injective hp hn
            (h0.trans (by simp [primeSubgroupMap]))))
          (p_nsmul_primeSubgroupMap hp hn _)⟩
        rw [h0] at hord; simp [primeSubgroupMap, hp.ne_one.symm] at hord }
  exact e1.trans e2.symm

/-- The connected component of `0` in `poeAddGraph (ZMod (p ^ n))` (`p` prime, `1 ≤ n`) has
cardinality `p`. -/
theorem card_zeroComponent_poeAddGraph_zmod_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Nat.card ((poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0) = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_congr (zeroComponentIsoPoeAddGraphZModPrime hp hn).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

/-- In `poeAddGraph (ZMod (p ^ n))` (`p` odd prime), every vertex `x` of order `p ^ k` (`2 ≤ k`)
has degree `p - 1`. -/
theorem poeAddGraph_zmod_prime_pow_degree_of_pow {p n k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    [NeZero p] [DecidableRel (poeAddGraph (ZMod (p ^ n))).Adj]
    {x : ZMod (p ^ n)} (hk : 2 ≤ k) (hx : addOrderOf x = p ^ k) :
    (poeAddGraph (ZMod (p ^ n))).degree x = p - 1 := by
  have hpx : p • x ≠ 0 := fun h0 ↦ by
    have hdvd : p ^ k ∣ p ^ 1 := by simpa [hx] using addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd; omega
  have hdvd_pn : p ^ k ∣ p ^ n := by
    have hd := addOrderOf_dvd_card (x := x); rwa [ZMod.card, hx] at hd
  have hpn : p ∣ p ^ n :=
    dvd_trans (by simpa using Nat.pow_dvd_pow p (by omega : 1 ≤ k)) hdvd_pn
  rw [← card_neighborFinset_eq_degree, ← Nat.totient_prime hp,
    ← card_filter_addOrderOf_zmod_eq_totient hpn]
  refine Finset.card_bij (fun y _ ↦ x + y) ?_ (fun _ _ _ _ ↦ add_left_cancel) ?_
  · intro y hy
    rw [mem_neighborFinset, poeAddGraph_adj_iff_isAddPGroup hp (isAddPGroup_zmod_prime_pow hp n)]
      at hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩
  · intro z hz
    have hord := (Finset.mem_filter.mp hz).2
    refine ⟨z - x, (mem_neighborFinset _ _ _).mpr ?_, add_sub_cancel x z⟩
    rw [poeAddGraph_adj_iff_isAddPGroup hp (isAddPGroup_zmod_prime_pow hp n), add_sub_cancel]
    refine ⟨fun hxeq ↦ hpx ?_, hord⟩
    have h2x : 2 • x = z := by rw [two_nsmul]; exact eq_sub_iff_add_eq.mp hxeq
    have hpz : p • z = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hord])
    exact (p_nsmul_two_nsmul_eq_zero_iff hp hp2
      (isAddPGroup_zmod_prime_pow hp n) x).mp (h2x ▸ hpz)

end PrimeAndConnected

/-! ### 3. Higher-Order Components, `kppMinusMatching`, and Structure Theorem -/

section HigherComponents

/-- In `poeAddGraph (ZMod (p ^ n))` (`p` odd prime), every connected component other than the
component of `0` is triangle-free. -/
theorem poeAddGraph_higherComponent_cliqueFree_three {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {c : (poeAddGraph (ZMod (p ^ n))).ConnectedComponent}
    (hc : c ≠ (poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0) :
    c.toSimpleGraph.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, -⟩ := is3Clique_iff.mp hs
  have hpA := isAddPGroup_zmod_prime_pow (n := n) hp
  have h12' : p • (x₁.1 + x₂.1) = 0 := p_nsmul_eq_zero_of_adj_of_isAddPGroup hp hpA h12
  have h23' : p • (x₂.1 + x₃.1) = 0 := p_nsmul_eq_zero_of_adj_of_isAddPGroup hp hpA h23
  have h31' : p • (x₃.1 + x₁.1) = 0 := p_nsmul_eq_zero_of_adj_of_isAddPGroup hp hpA h13.symm
  have hp2x : p • (2 • x₁.1) = 0 := by
    rw [show 2 • x₁.1 = (x₁.1 + x₂.1) - (x₂.1 + x₃.1) + (x₃.1 + x₁.1) by rw [two_nsmul]; abel,
      smul_add, smul_sub, h12', h23', h31', sub_zero, zero_add]
  exact p_nsmul_ne_zero_of_ne_zeroComponent hp hc x₁.2
    ((p_nsmul_two_nsmul_eq_zero_iff hp hp2 hpA x₁.1).mp hp2x)

/-- In `poeAddGraph (ZMod (p ^ n))` (`p` odd prime), every connected component other than the
component of `0` contains no `3`-cycle. -/
theorem poeAddGraph_higherComponent_no_three_cycle {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {c : (poeAddGraph (ZMod (p ^ n))).ConnectedComponent}
    (hc : c ≠ (poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0) :
    ¬ ∃ (u : c) (w : c.toSimpleGraph.Walk u u), w.IsCycle ∧ w.length = 3 := fun hcyc ↦ by
  classical
  obtain ⟨s, hs⟩ := is3Clique_iff_exists_cycle_length_three.mpr hcyc
  exact poeAddGraph_higherComponent_cliqueFree_three hp hp2 hc s hs

/-- If `x` has order `≠ 1, p` in an odd additive abelian `p`-group `A`, and distinct `y₁ ≠ y₂`
are both adjacent to `x` in `poeAddGraph A`, then `y₁` is adjacent to `-y₂`. -/
theorem poeAddGraph_adj_neg_of_adj_of_ne {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hp2 : 2 < p) (hA : IsAddPGroup p A) {x y₁ y₂ : A}
    (hx0 : x ≠ 0) (hxp : addOrderOf x ≠ p) (hy12 : y₁ ≠ y₂)
    (h1 : (poeAddGraph A).Adj x y₁) (h2 : (poeAddGraph A).Adj x y₂) :
    (poeAddGraph A).Adj y₁ (-y₂) := by
  have hpx : p • x ≠ 0 := fun h ↦ hxp (addOrderOf_eq_prime_of_nsmul_eq_zero hp hx0 h)
  have h1' := p_nsmul_eq_zero_of_adj_of_isAddPGroup hp hA h1
  have h2' := p_nsmul_eq_zero_of_adj_of_isAddPGroup hp hA h2
  rw [poeAddGraph_adj_iff_isAddPGroup hp hA]
  refine ⟨fun heq ↦ hpx ?_, addOrderOf_eq_prime_of_nsmul_eq_zero hp
    (by rwa [← sub_eq_add_neg, sub_ne_zero]) ?_⟩
  · have hp2x : p • (2 • x) = 0 := by
      rw [show 2 • x = (x + y₁) + (x + y₂) - (y₁ + y₂) by rw [two_nsmul]; abel,
        eq_neg_iff_add_eq_zero.mp heq, sub_zero, smul_add, h1', h2', add_zero]
    exact (p_nsmul_two_nsmul_eq_zero_iff hp hp2 hA x).mp hp2x
  · rw [show y₁ + -y₂ = (x + y₁) - (x + y₂) by abel, smul_sub, h1', h2', sub_zero]

private lemma p_nsmul_alt_walk_eq_zero {p : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hA : IsAddPGroup p A) {a b : A} (w : (poeAddGraph A).Walk a b) :
    p • (if Even w.length then a - b else a + b) = 0 := by
  induction w with
  | nil => simp
  | @cons u v z hadj q ih =>
    have huv := p_nsmul_eq_zero_of_adj_of_isAddPGroup hp hA hadj
    rcases Nat.even_or_odd q.length with hqe | hqo
    · have hqo' : ¬ Even (q.length + 1) := by simpa [Nat.even_add_one] using hqe
      simp only [Walk.length_cons, hqo', ↓reduceIte]; simp only [hqe, ↓reduceIte] at ih
      rw [show u + z = (u + v) - (v - z) by abel, smul_sub, huv, ih, sub_zero]
    · have hqe' : Even (q.length + 1) := by
        simpa [Nat.even_add_one] using Nat.not_even_iff_odd.mpr hqo
      simp only [Walk.length_cons, hqe', ↓reduceIte]
      simp only [Nat.not_even_iff_odd.mpr hqo, ↓reduceIte] at ih
      rw [show u - z = (u + v) - (v + z) by abel, smul_sub, huv, ih, sub_zero]

/-- Every higher-order connected component of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime) is
bipartite. -/
theorem poeAddGraph_higherComponent_isBipartite {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {c : (poeAddGraph (ZMod (p ^ n))).ConnectedComponent}
    (hc : c ≠ (poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0) :
    c.toSimpleGraph.IsBipartite := by
  rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle]
  rintro ⟨u, w, _, hodd⟩
  have hpA := isAddPGroup_zmod_prime_pow (n := n) hp
  have hw := p_nsmul_alt_walk_eq_zero hp hpA (w.map c.toSimpleGraph_hom)
  rw [Walk.length_map, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)),
    ← two_nsmul] at hw
  exact p_nsmul_ne_zero_of_ne_zeroComponent hp hc u.2
    ((p_nsmul_two_nsmul_eq_zero_iff hp hp2 hpA u.1).mp hw)

/-- Every higher-order connected component of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime) is
`2`-colorable. -/
theorem poeAddGraph_higherComponent_colorable_two {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {c : (poeAddGraph (ZMod (p ^ n))).ConnectedComponent}
    (hc : c ≠ (poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0) :
    c.toSimpleGraph.Colorable 2 :=
  poeAddGraph_higherComponent_isBipartite hp hp2 hc

/-- The canonical `(p - 1)`-regular bipartite graph `K_{p,p} - M` on `ZMod p ⊕ ZMod p`, where
`.inl a` is adjacent to `.inr b` iff `a ≠ b`. -/
def kppMinusMatching (p : ℕ) : SimpleGraph (ZMod p ⊕ ZMod p) where
  Adj u v := match u, v with
    | .inl a, .inr b => a ≠ b
    | .inr b, .inl a => a ≠ b
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with a | a <;> rcases v with b | b <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with a | a <;> exact h⟩

/-- Definitional expansion of `kppMinusMatching`. -/
theorem kppMinusMatching_def (p : ℕ) :
    (kppMinusMatching p).Adj = fun u v ↦ match u, v with
      | .inl a, .inr b => a ≠ b
      | .inr b, .inl a => a ≠ b
      | _, _ => False := by
  ext u v; rcases u with a | a <;> rcases v with b | b <;> simp [kppMinusMatching]

@[simp, grind =]
theorem kppMinusMatching_adj_inl_inr (p : ℕ) (a b : ZMod p) :
    (kppMinusMatching p).Adj (.inl a) (.inr b) ↔ a ≠ b := Iff.rfl

@[simp, grind =]
theorem kppMinusMatching_adj_inr_inl (p : ℕ) (b a : ZMod p) :
    (kppMinusMatching p).Adj (.inr b) (.inl a) ↔ a ≠ b := Iff.rfl

@[simp]
theorem kppMinusMatching_adj_inl_inl (p : ℕ) (a b : ZMod p) :
    ¬ (kppMinusMatching p).Adj (.inl a) (.inl b) := fun h ↦ by cases h

@[simp]
theorem kppMinusMatching_adj_inr_inr (p : ℕ) (a b : ZMod p) :
    ¬ (kppMinusMatching p).Adj (.inr a) (.inr b) := fun h ↦ by cases h

/-- Decidable adjacency for `kppMinusMatching`. -/
instance instDecidableRelKppMinusMatchingAdj (p : ℕ) :
    DecidableRel (kppMinusMatching p).Adj
  | .inl a, .inr b => inferInstanceAs (Decidable (a ≠ b))
  | .inr b, .inl a => inferInstanceAs (Decidable (a ≠ b))
  | .inl a, .inl b => isFalse (kppMinusMatching_adj_inl_inl p a b)
  | .inr a, .inr b => isFalse (kppMinusMatching_adj_inr_inr p a b)

private lemma card_kppMinusMatching (p : ℕ) [NeZero p] :
    Fintype.card (ZMod p ⊕ ZMod p) = 2 * p := by rw [Fintype.card_sum, ZMod.card, two_mul]

/-- `kppMinusMatching p` is `(p - 1)`-regular whenever `[NeZero p]`. -/
theorem isRegularOfDegree_kppMinusMatching (p : ℕ) [NeZero p] :
    (kppMinusMatching p).IsRegularOfDegree (p - 1) := by
  intro u; rw [← card_neighborFinset_eq_degree]
  rcases u with a | b
  · have hnf : (kppMinusMatching p).neighborFinset (.inl a) =
        (Finset.univ.erase a).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (c | c) <;> simp [ne_comm]
    rw [hnf, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
  · have hnf : (kppMinusMatching p).neighborFinset (.inr b) =
        (Finset.univ.erase b).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (c | c) <;> simp
    rw [hnf, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]

/-- `kppMinusMatching p` is `2`-colorable (bipartite). -/
theorem colorable_two_kppMinusMatching (p : ℕ) : (kppMinusMatching p).Colorable 2 :=
  ⟨Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) fun {u v} h ↦ by
    rcases u with a | a <;> rcases v with b | b <;> simp at h ⊢⟩

/-- For `3 ≤ p`, `kppMinusMatching p` is connected. -/
theorem connected_kppMinusMatching {p : ℕ} (hp : 3 ≤ p) : (kppMinusMatching p).Connected := by
  have : NeZero p := ⟨by omega⟩
  have hex_ne₂ : ∀ x y : ZMod p, ∃ z : ZMod p, z ≠ x ∧ z ≠ y := fun x y ↦ by
    have hlt : ({x, y} : Finset (ZMod p)).card < (Finset.univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card]; exact Finset.card_le_two.trans_lt (by omega)
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz; exact ⟨z, hz.1, hz.2⟩
  have h_inl_inl : ∀ a a' : ZMod p, (kppMinusMatching p).Reachable (.inl a) (.inl a') :=
    fun a a' ↦ by
      obtain ⟨c, hca, hca'⟩ := hex_ne₂ a a'
      exact (Adj.reachable ((kppMinusMatching_adj_inl_inr p a c).mpr hca.symm)).trans
        (Adj.reachable ((kppMinusMatching_adj_inr_inl p c a').mpr hca'.symm))
  have h_inl_inr : ∀ a b : ZMod p, (kppMinusMatching p).Reachable (.inl a) (.inr b) :=
    fun a b ↦ by
      by_cases hab : a = b
      · subst hab; obtain ⟨c, hca, _⟩ := hex_ne₂ a a
        exact (h_inl_inl a c).trans (Adj.reachable ((kppMinusMatching_adj_inl_inr p c a).mpr hca))
      · exact Adj.reachable ((kppMinusMatching_adj_inl_inr p a b).mpr hab)
  refine ⟨fun u v ↦ ?_⟩
  rcases u with a | a <;> rcases v with b | b
  · exact h_inl_inl a b
  · exact h_inl_inr a b
  · exact (h_inl_inr b a).symm
  · obtain ⟨c, hca, _⟩ := hex_ne₂ a a
    exact (Adj.reachable ((kppMinusMatching_adj_inr_inl p a c).mpr hca)).trans (h_inl_inr c b)

private noncomputable def componentIsoKppOfNeZero {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) (x : ZMod (p ^ n)) (hx : p • x ≠ 0) :
    ((poeAddGraph (ZMod (p ^ n))).connectedComponentMk x).toSimpleGraph ≃g
      kppMinusMatching p := by
  let f : ZMod p ⊕ ZMod p → ZMod (p ^ n) :=
    Sum.elim (fun a ↦ x + primeSubgroupMap a) (fun b ↦ -x - primeSubgroupMap b)
  have h2px : p • (2 • x) ≠ 0 := fun h ↦
    hx ((p_nsmul_two_nsmul_eq_zero_iff hp hp2 (isAddPGroup_zmod_prime_pow hp n) x).mp h)
  have hlr_ne : ∀ a b : ZMod p, x + primeSubgroupMap a ≠ -x - primeSubgroupMap b := fun a b h ↦
    h2px (by
      have heq : 2 • x = -primeSubgroupMap (p := p) (n := n) (a + b) := by
        rw [two_nsmul, primeSubgroupMap_add hp hn, eq_neg_iff_add_eq_zero,
          show x + x + (primeSubgroupMap a + primeSubgroupMap b) =
            (x + primeSubgroupMap a) - (-x - primeSubgroupMap b) by abel, sub_eq_zero.mpr h]
      rw [heq, smul_neg, p_nsmul_primeSubgroupMap hp hn, neg_zero])
  have hinj : Function.Injective f := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (primeSubgroupMap_injective hp hn (add_left_cancel h))
    · exact absurd h (hlr_ne a₁ b₂)
    · exact absurd h.symm (hlr_ne a₂ b₁)
    · have h' : -x - primeSubgroupMap b₁ = -x - primeSubgroupMap b₂ := h
      exact congrArg Sum.inr (primeSubgroupMap_injective hp hn
        (neg_inj.mp (add_left_cancel (a := -x) (by simpa [sub_eq_add_neg] using h'))))
  let S : Set (ZMod (p ^ n)) := Set.range f
  have hprime_iff : ∀ a b : ZMod p,
      addOrderOf (primeSubgroupMap (p := p) (n := n) (a - b)) = p ↔ a ≠ b := fun a b ↦
    ⟨fun ho hab ↦ by subst hab; simp [primeSubgroupMap, hp.ne_one.symm] at ho,
     fun hne ↦ addOrderOf_eq_prime_of_nsmul_eq_zero hp
       (fun h0 ↦ hne (sub_eq_zero.mp (primeSubgroupMap_injective hp hn
         (h0.trans (by simp [primeSubgroupMap]))))) (p_nsmul_primeSubgroupMap hp hn _)⟩
  have hadj_f : ∀ u v : ZMod p ⊕ ZMod p,
      (poeAddGraph (ZMod (p ^ n))).Adj (f u) (f v) ↔ (kppMinusMatching p).Adj u v := fun u v ↦ by
    rw [poeAddGraph_adj_iff_isAddPGroup hp (isAddPGroup_zmod_prime_pow hp n)]
    rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
    · refine iff_of_false ?_ (kppMinusMatching_adj_inl_inl p a₁ a₂)
      rintro ⟨_, hord⟩
      have hpz : p • (f (.inl a₁) + f (.inl a₂)) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hord])
      have hsum : f (.inl a₁) + f (.inl a₂) = 2 • x + primeSubgroupMap (a₁ + a₂) := by
        simp only [f, Sum.elim_inl, two_nsmul, primeSubgroupMap_add hp hn]; abel
      rw [hsum, smul_add, p_nsmul_primeSubgroupMap hp hn, add_zero] at hpz; exact h2px hpz
    · have hne : f (.inl a₁) ≠ f (.inr b₂) := fun h ↦ by cases hinj h
      have hsum : f (.inl a₁) + f (.inr b₂) = primeSubgroupMap (a₁ - b₂) := by
        simp only [f, Sum.elim_inl, Sum.elim_inr, primeSubgroupMap_sub hp hn]; abel
      simp only [kppMinusMatching_adj_inl_inr, hsum, hprime_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩
    · have hne : f (.inr b₁) ≠ f (.inl a₂) := fun h ↦ by cases hinj h
      have hsum : f (.inr b₁) + f (.inl a₂) = primeSubgroupMap (a₂ - b₁) := by
        simp only [f, Sum.elim_inl, Sum.elim_inr, primeSubgroupMap_sub hp hn]; abel
      simp only [kppMinusMatching_adj_inr_inl, hsum, hprime_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩
    · refine iff_of_false ?_ (kppMinusMatching_adj_inr_inr p b₁ b₂)
      rintro ⟨_, hord⟩
      have hpz : p • (f (.inr b₁) + f (.inr b₂)) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hord])
      have hsum : f (.inr b₁) + f (.inr b₂) = -(2 • x + primeSubgroupMap (b₁ + b₂)) := by
        simp only [f, Sum.elim_inr, two_nsmul, primeSubgroupMap_add hp hn]; abel
      rw [hsum, smul_neg, neg_eq_zero, smul_add, p_nsmul_primeSubgroupMap hp hn, add_zero] at hpz
      exact h2px hpz
  let iso_kpp : (poeAddGraph (ZMod (p ^ n))).induce S ≃g kppMinusMatching p :=
    SimpleGraph.Iso.symm
      { toEquiv := Equiv.ofInjective f hinj
        map_rel_iff' := fun {u v} ↦ by
          change (poeAddGraph (ZMod (p ^ n))).Adj (f u) (f v) ↔ (kppMinusMatching p).Adj u v
          exact hadj_f u v }
  have hconn : ((poeAddGraph (ZMod (p ^ n))).induce S).Connected := by
    have hc_kpp := connected_kppMinusMatching (by omega : 3 ≤ p)
    refine ⟨fun a b ↦ Iso.reachable_iff.mp (hc_kpp (iso_kpp a) (iso_kpp b))⟩
  have hclosed :
      ∀ ⦃u v : ZMod (p ^ n)⦄, u ∈ S → (poeAddGraph (ZMod (p ^ n))).Adj u v → v ∈ S := by
    rintro u v ⟨w, rfl⟩ hadj
    obtain ⟨c, hc⟩ := (p_nsmul_eq_zero_iff_exists_primeSubgroupMap hp hn (f w + v)).mp
      (p_nsmul_eq_zero_of_adj_of_isAddPGroup hp (isAddPGroup_zmod_prime_pow hp n) hadj)
    rcases w with a | b
    · refine ⟨.inr (a - c), ?_⟩
      simp only [f, Sum.elim_inl, Sum.elim_inr, primeSubgroupMap_sub hp hn] at hc ⊢
      rw [hc]; abel
    · refine ⟨.inl (b + c), ?_⟩
      simp only [f, Sum.elim_inl, Sum.elim_inr, primeSubgroupMap_add hp hn] at hc ⊢
      rw [hc]; abel
  exact (connectedComponentToSimpleGraphIsoOfClosed hconn hclosed
    ⟨.inl 0, by simp [f, primeSubgroupMap]⟩).trans iso_kpp

/-- Every connected component of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime, `1 ≤ n`) distinct
from the component of `0` is isomorphic to `kppMinusMatching p`. -/
noncomputable def higherComponentIsoKppMinusMatching {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) {c : (poeAddGraph (ZMod (p ^ n))).ConnectedComponent}
    (hc : c ≠ (poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0) :
    c.toSimpleGraph ≃g kppMinusMatching p := by
  let x := c.nonempty_supp.some
  have hx_mem : x ∈ c.supp := c.nonempty_supp.some_mem
  have hx_eq : (poeAddGraph (ZMod (p ^ n))).connectedComponentMk x = c :=
    (ConnectedComponent.mem_supp_iff c x).mp hx_mem
  have hpx : p • x ≠ 0 := p_nsmul_ne_zero_of_ne_zeroComponent hp hc hx_mem
  let e0 : c.toSimpleGraph ≃g
      ((poeAddGraph (ZMod (p ^ n))).connectedComponentMk x).toSimpleGraph :=
    { toEquiv := Equiv.subtypeEquivRight fun v ↦ by rw [hx_eq]
      map_rel_iff' := Iff.rfl }
  exact e0.trans (componentIsoKppOfNeZero hp hp2 hn x hpx)

private def kppMinusMatchingEquiv (p : ℕ) [NeZero p] :
    ZMod p ⊕ ZMod p ≃ Fin 2 × Fin p where
  toFun
    | .inl a => (0, ⟨a.val, ZMod.val_lt a⟩)
    | .inr a => (1, ⟨a.val, ZMod.val_lt a⟩)
  invFun u := if u.1 = 0 then .inl (u.2.val : ZMod p) else .inr (u.2.val : ZMod p)
  left_inv
    | .inl a => congrArg Sum.inl (ZMod.natCast_zmod_val a)
    | .inr a => congrArg Sum.inr (ZMod.natCast_zmod_val a)
  right_inv
    | ⟨⟨0, _⟩, j⟩ => Prod.ext rfl (Fin.ext (ZMod.val_natCast_of_lt j.isLt))
    | ⟨⟨1, _⟩, j⟩ => Prod.ext rfl (Fin.ext (ZMod.val_natCast_of_lt j.isLt))
    | ⟨⟨_ + 2, hi⟩, _⟩ => absurd hi (by omega)

/-- Graph isomorphism bridging `kppMinusMatching p` to the canonical crown graph
`SimpleGraph.crownGraph p`. -/
def kppMinusMatchingIsoCrownGraph (p : ℕ) [NeZero p] :
    kppMinusMatching p ≃g SimpleGraph.crownGraph p where
  toEquiv := kppMinusMatchingEquiv p
  map_rel_iff' {u v} := by
    rcases u with a | a <;> rcases v with b | b
    · simp [kppMinusMatchingEquiv]
    · simp only [kppMinusMatchingEquiv, Equiv.coe_fn_mk, SimpleGraph.crownGraph_adj,
        kppMinusMatching_adj_inl_inr]
      refine ⟨fun ⟨_, h⟩ hab ↦ h (by subst hab; rfl),
        fun hab ↦ ⟨by decide, fun h ↦ hab ((ZMod.val_injective p) (Fin.mk.inj h))⟩⟩
    · simp only [kppMinusMatchingEquiv, Equiv.coe_fn_mk, SimpleGraph.crownGraph_adj,
        kppMinusMatching_adj_inr_inl]
      refine ⟨fun ⟨_, h⟩ hab ↦ h (by subst hab; rfl),
        fun hab ↦ ⟨by decide, fun h ↦ hab ((ZMod.val_injective p) (Fin.mk.inj h.symm))⟩⟩
    · simp [kppMinusMatchingEquiv]

/-- Every connected component of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime, `1 ≤ n`) distinct
from the component of `0` is isomorphic to the canonical crown graph
`SimpleGraph.crownGraph p`. -/
noncomputable def higherComponentIsoCrownGraph {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) [NeZero p] {c : (poeAddGraph (ZMod (p ^ n))).ConnectedComponent}
    (hc : c ≠ (poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0) :
    c.toSimpleGraph ≃g SimpleGraph.crownGraph p :=
  (higherComponentIsoKppMinusMatching hp hp2 hn hc).trans (kppMinusMatchingIsoCrownGraph p)

/-- For an odd prime `p` and `1 ≤ n`, `2 * p` divides `p ^ n - p` and
`p ^ n - p = 2 * p * ((p ^ n - p) / (2 * p))`. -/
theorem two_mul_prime_dvd_prime_pow_sub_prime {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) :
    2 * p ∣ p ^ n - p ∧ p ^ n - p = 2 * p * ((p ^ n - p) / (2 * p)) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ : Even (p ^ (n - 1) - 1) := by
    obtain ⟨m, hm⟩ := hodd.pow (n := n - 1); exact ⟨m, by omega⟩
  have hmul : p ^ n - p = p * (p ^ (n - 1) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hn]
  have hdvd : 2 * p ∣ p ^ n - p := ⟨k, by rw [hmul, hk]; ring⟩
  exact ⟨hdvd, (Nat.mul_div_cancel' hdvd).symm⟩

/-- Number of higher-order connected components of `poeAddGraph (ZMod (p ^ n))` (`p` odd prime,
`1 ≤ n`), computed via uniform component counting: `(p ^ n - p) / (2 * p)`. -/
theorem ncard_higherComponents_poeAddGraph_zmod_prime_pow {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) :
    Nat.card {c : (poeAddGraph (ZMod (p ^ n))).ConnectedComponent //
        c ≠ (poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0} =
      (p ^ n - p) / (2 * p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  classical
  let T : Finset (ZMod (p ^ n)) := Finset.univ.filter fun x ↦ p • x ≠ 0
  have hS_card : (Finset.univ.filter fun x : ZMod (p ^ n) ↦ p • x = 0).card = p := by
    simpa using card_filter_prime_pow_nsmul_eq_zero_zmod (p := p) (n := n) (k := 1) hn
  have hT_card : T.card = p ^ n - p := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod (p ^ n)))) (fun x : ZMod (p ^ n) ↦ p • x = 0)
    rw [hS_card, Finset.card_univ, ZMod.card] at hpart; change p + T.card = p ^ n at hpart; omega
  have hclosed : ∀ u ∈ T, ∀ v, (poeAddGraph (ZMod (p ^ n))).Adj u v → v ∈ T :=
    fun u hu v hadj ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact fun hv ↦ hu
        ((p_nsmul_eq_zero_iff_of_adj hp (isAddPGroup_zmod_prime_pow hp n) hadj).mpr hv)
  have hcard : ∀ u ∈ T, Nat.card ((poeAddGraph (ZMod (p ^ n))).connectedComponentMk u) = 2 * p :=
    fun u hu ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [Nat.card_congr (componentIsoKppOfNeZero hp hp2 hn u hu).toEquiv,
        Nat.card_eq_fintype_card, card_kppMinusMatching p]
  have hcount := (ncard_components_of_closed_uniform_card T (2 * p) (by omega) hclosed hcard).2
  rw [hT_card] at hcount
  have heqv : {c : (poeAddGraph (ZMod (p ^ n))).ConnectedComponent //
      c ≠ (poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0} ≃
      {c : (poeAddGraph (ZMod (p ^ n))).ConnectedComponent //
        ∃ u ∈ T, (poeAddGraph (ZMod (p ^ n))).connectedComponentMk u = c} :=
    Equiv.subtypeEquivRight fun c ↦
      ⟨fun hc ↦ by
        obtain ⟨u, rfl⟩ := c.exists_rep
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          p_nsmul_ne_zero_of_ne_zeroComponent hp hc
            ((ConnectedComponent.mem_supp_iff _ _).mpr rfl)⟩, rfl⟩,
       fun ⟨u, hu, huc⟩ hc ↦ by
         simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hu
         exact hu ((p_nsmul_eq_zero_iff_of_reachable hp (isAddPGroup_zmod_prime_pow hp n)
           (ConnectedComponent.exact (huc.trans hc))).mpr (smul_zero p))⟩
  rw [Nat.card_congr heqv]; exact hcount

/-- Structural decomposition of `poeAddGraph (ZMod (p ^ n))` for an odd prime `p` and `2 ≤ n`:
the component of `0` is isomorphic to `poeAddGraph (ZMod p)`, and the remaining
`(p ^ n - p) / (2 * p)` components are each `(p - 1)`-regular, bipartite (`2`-colorable), of
cardinality `2 * p`, and isomorphic to both `kppMinusMatching p` and `SimpleGraph.crownGraph p`. -/
theorem structure_theorem_poeAddGraph_zmod_prime_pow {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 2 ≤ n) :
    Nonempty (((poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0).toSimpleGraph ≃g
      poeAddGraph (ZMod p)) ∧
    2 * p ∣ p ^ n - p ∧
    p ^ n - p = 2 * p * ((p ^ n - p) / (2 * p)) ∧
    Nat.card {c : (poeAddGraph (ZMod (p ^ n))).ConnectedComponent //
      c ≠ (poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0} = (p ^ n - p) / (2 * p) ∧
    ∀ c : (poeAddGraph (ZMod (p ^ n))).ConnectedComponent,
      c ≠ (poeAddGraph (ZMod (p ^ n))).connectedComponentMk 0 →
        Nonempty (c.toSimpleGraph ≃g kppMinusMatching p) ∧
        Nonempty (c.toSimpleGraph ≃g SimpleGraph.crownGraph p) ∧
        (∀ [c.toSimpleGraph.LocallyFinite], c.toSimpleGraph.IsRegularOfDegree (p - 1)) ∧
        c.toSimpleGraph.IsBipartite ∧
        c.toSimpleGraph.Colorable 2 ∧
        Nat.card c = 2 * p := by
  have hn1 : 1 ≤ n := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hdvd, hmul⟩ := two_mul_prime_dvd_prime_pow_sub_prime hp hp2 hn1
  refine ⟨⟨zeroComponentIsoPoeAddGraphZModPrime hp hn1⟩, hdvd, hmul,
    ncard_higherComponents_poeAddGraph_zmod_prime_pow hp hp2 hn1, fun c hc ↦ ?_⟩
  let hiso := higherComponentIsoKppMinusMatching hp hp2 hn1 hc
  classical
  have : Finite c := inferInstance
  have : Fintype c := Fintype.ofFinite c
  refine ⟨⟨hiso⟩, ⟨higherComponentIsoCrownGraph hp hp2 hn1 hc⟩, fun v ↦ ?_,
    poeAddGraph_higherComponent_isBipartite hp hp2 hc,
    poeAddGraph_higherComponent_colorable_two hp hp2 hc, ?_⟩
  · convert (iso_degree_eq hiso v).trans (isRegularOfDegree_kppMinusMatching p (hiso v))
  · rw [Nat.card_congr hiso.toEquiv, Nat.card_eq_fintype_card, card_kppMinusMatching p]

end HigherComponents

end Papers.arxiv_2603_19669
