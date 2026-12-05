module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.Defs
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Weak Repair Under Disjoint Unions, Transfer Surplus, and Repeated Copies

Formalization of Section 4.1 (transfer surplus $\Delta_{J,k}(\boldsymbol\delta)$, the weak transfer
theorem for $\beta_k(G \sqcup H)$, and the general equality/defect criteria for $B_{\mathrm w}(G
\sqcup H)$) and the first half of Section 4.2 (repeated graphs $mG$, cyclic relabeling, the
asymptotic $k$-fixing number theorem for $\beta_k(mG)$, and the characterization of additivity over
repetitions) of Jiang, Jiang, Li, Wang, and Zhang (`arXiv:2610.13556`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2610_13556.feasibleProfilesOf_sum`,
  `Papers.arxiv_2610_13556.minProperDist_sum`,
  `Papers.arxiv_2610_13556.paletteRadius_sum_eq_sup`: profile and repair-distance decompositions
  on disjoint unions $G \sqcup H$.
- `Papers.arxiv_2610_13556.transferSurplus`,
  `Papers.arxiv_2610_13556.maxTransferSurplus`,
  `Papers.arxiv_2610_13556.maxTransferSurplusNat`: the transfer surplus
  $\Delta_{J,k}(\boldsymbol\delta) \in \mathbb Z \cup \{-\infty\}$ and maximum transfer surplus
  $T_k(G, H)$.
- `Papers.arxiv_2610_13556.paletteWeakVillainy_sum_eq`,
  `Papers.arxiv_2610_13556.paletteWeakVillainy_sum_eq_nat`: exact transfer identity
  $\beta_k(G \sqcup H) = \beta_k(G) + \beta_k(H) + T_k(G, H)$ and defect bounds
  $0 \le T_k(G, H) \le \varepsilon_k(G) + \varepsilon_k(H)$.
- `Papers.arxiv_2610_13556.weakVillainy_sum_eq_iff_equal_chromaticNumber`,
  `Papers.arxiv_2610_13556.weakVillainy_sum_sub_eq`: equality and signed-defect criteria for
  $B_{\mathrm w}(G \sqcup H) - B_{\mathrm w}(G) - B_{\mathrm w}(H)$.
- `Papers.arxiv_2610_13556.repGraph`: the $m$-fold disjoint union $mG$ on `Fin m × V`.
- `Papers.arxiv_2610_13556.paletteWeakVillainy_repGraph_bounds`,
  `Papers.arxiv_2610_13556.paletteWeakVillainy_repGraph_eq_of_dvd`,
  `Papers.arxiv_2610_13556.tendsto_paletteWeakVillainy_repGraph_div`: cyclic-relabeling bounds,
  exactness when $k \mid m$, and limit $\lim_{m \to \infty} \beta_k(mG)/m = F_k(G)$.
- `Papers.arxiv_2610_13556.all_repetition_weakVillainy_tfae`: equivalence of
  $B_{\mathrm w}(G) = F_k(G)$, additivity over all repetitions $m \ge 1$, and additivity at $m = k$.

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`):
  - : `transferSurplus`, `transferSurplus_zero`,
    `transferSurplus_le_paletteDefect`.
  - : `maxTransferSurplus`, `maxTransferSurplusNat`,
    `paletteWeakVillainy_sum_eq`, `paletteWeakVillainy_sum_eq_nat`.
  - : `weakVillainy_sum_eq_iff_equal_chromaticNumber`,
    `weakVillainy_sum_eq_of_fixingNumber_eq`, `paletteCorrection`, `weakVillainy_sum_sub_eq`,
    `weakVillainy_sum_superadditive_iff`, `weakVillainy_sum_eq_iff_general`.
  - : `repGraph`, `paletteWeakVillainy_repGraph_bounds`,
    `paletteWeakVillainy_repGraph_eq_of_dvd`, `tendsto_paletteWeakVillainy_repGraph_div`.
  - : `all_repetition_weakVillainy_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

/-! ### Disjoint union coloring and profile decompositions -/

section DisjointUnionProfiles

/-- Proper $k$-coloring profiles of `G ⊕g H` are sums of proper $k$-coloring profiles of `G` and
`H`: $\mathcal M_k(G \sqcup H) = \mathcal M_k(G) + \mathcal M_k(H)$. -/
theorem feasibleProfilesOf_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (p : Fin k → ℕ) :
    p ∈ feasibleProfilesOf (G ⊕g H) k ↔
      ∃ p₁ ∈ feasibleProfilesOf G k, ∃ p₂ ∈ feasibleProfilesOf H k, p₁ + p₂ = p := by
  simp only [mem_feasibleProfilesOf_iff]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨profile y.sumLeft, ⟨y.sumLeft, rfl⟩, profile y.sumRight, ⟨y.sumRight, rfl⟩, ?_⟩
    have hy : (y : V ⊕ W → Fin k) = Sum.elim y.sumLeft y.sumRight := by
      ext (v | w) <;> rfl
    rw [hy, profile_sumElim]
  · rintro ⟨_, ⟨y₁, rfl⟩, _, ⟨y₂, rfl⟩, rfl⟩
    exact ⟨y₁.sum y₂, profile_sumElim y₁ y₂⟩

/-- All $k$-color profiles of `G ⊕g H` are sums of profiles in `allProfiles G k` and
`allProfiles H k`. -/
lemma allProfiles_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (m : Fin k → ℕ) :
    m ∈ allProfiles (G ⊕g H) k ↔
      ∃ a ∈ allProfiles G k, ∃ c ∈ allProfiles H k, a + c = m := by
  simp only [mem_allProfiles_iff_exists]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨profile (w ∘ Sum.inl), ⟨w ∘ Sum.inl, rfl⟩,
      profile (w ∘ Sum.inr), ⟨w ∘ Sum.inr, rfl⟩, ?_⟩
    have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      ext (v | u) <;> rfl
    conv_rhs => rw [hw]
    exact (profile_sumElim _ _).symm
  · rintro ⟨_, ⟨w₁, rfl⟩, _, ⟨w₂, rfl⟩, rfl⟩
    exact ⟨Sum.elim w₁ w₂, profile_sumElim w₁ w₂⟩

/-- Minimum distance to a proper $k$-coloring splits additively across a disjoint union when both
summands are $k$-colorable. -/
theorem minProperDist_sum {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.Colorable k) (hH : H.Colorable k) (w₁ : V → Fin k) (w₂ : W → Fin k) :
    minProperDist (G ⊕g H) k (Sum.elim w₁ w₂) = minProperDist G k w₁ + minProperDist H k w₂ := by
  apply le_antisymm
  · obtain ⟨y₁, hy₁⟩ := exists_coloring_hammingDist_eq_minProperDist hG w₁
    obtain ⟨y₂, hy₂⟩ := exists_coloring_hammingDist_eq_minProperDist hH w₂
    calc minProperDist (G ⊕g H) k (Sum.elim w₁ w₂)
        ≤ hammingDist (Sum.elim w₁ w₂) (y₁.sum y₂) := minProperDist_le _ _
      _ = hammingDist w₁ y₁ + hammingDist w₂ y₂ := TauCeti.hammingDist_sumElim w₁ y₁ w₂ y₂
      _ = minProperDist G k w₁ + minProperDist H k w₂ := by rw [hy₁, hy₂]
  · have hGH : (G ⊕g H).Colorable k := colorable_sum.mpr ⟨hG, hH⟩
    obtain ⟨y, hy⟩ := exists_coloring_hammingDist_eq_minProperDist hGH (Sum.elim w₁ w₂)
    have hy_eq : (y : V ⊕ W → Fin k) = Sum.elim y.sumLeft y.sumRight := by
      ext (v | w) <;> rfl
    calc minProperDist G k w₁ + minProperDist H k w₂
        ≤ hammingDist w₁ y.sumLeft + hammingDist w₂ y.sumRight :=
          Nat.add_le_add (minProperDist_le w₁ y.sumLeft) (minProperDist_le w₂ y.sumRight)
      _ = hammingDist (Sum.elim w₁ w₂) (Sum.elim y.sumLeft y.sumRight) :=
          (TauCeti.hammingDist_sumElim w₁ y.sumLeft w₂ y.sumRight).symm
      _ = hammingDist (Sum.elim w₁ w₂) y := by rw [← hy_eq]
      _ = minProperDist (G ⊕g H) k (Sum.elim w₁ w₂) := hy

/-- The sum of local palette radii bounds the palette radius of `a + c` on `G ⊕g H` from below. -/
lemma paletteRadius_add_le_paletteRadius_sum {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.Colorable k) (hH : H.Colorable k)
    {a : Fin k → ℕ} (ha : a ∈ allProfiles G k) {c : Fin k → ℕ} (hc : c ∈ allProfiles H k) :
    paletteRadius G k a + paletteRadius H k c ≤ paletteRadius (G ⊕g H) k (a + c) := by
  obtain ⟨w₁, hw₁⟩ := wordClass_nonempty_of_mem_allProfiles ha
  obtain ⟨w₂, hw₂⟩ := wordClass_nonempty_of_mem_allProfiles hc
  obtain ⟨w₁', hw₁', hEq₁⟩ := Finset.exists_mem_eq_sup' ⟨w₁, hw₁⟩ (minProperDist G k)
  obtain ⟨w₂', hw₂', hEq₂⟩ := Finset.exists_mem_eq_sup' ⟨w₂, hw₂⟩ (minProperDist H k)
  have hmem : Sum.elim w₁' w₂' ∈ wordClass (G ⊕g H) k (a + c) := by
    rw [mem_wordClass_iff, profile_sumElim,
      (mem_wordClass_iff G k a w₁').mp hw₁', (mem_wordClass_iff H k c w₂').mp hw₂']
  have hsup₁ : paletteRadius G k a = minProperDist G k w₁' :=
    (Finset.sup'_eq_sup ⟨w₁, hw₁⟩ (minProperDist G k)).symm.trans hEq₁
  have hsup₂ : paletteRadius H k c = minProperDist H k w₂' :=
    (Finset.sup'_eq_sup ⟨w₂, hw₂⟩ (minProperDist H k)).symm.trans hEq₂
  rw [hsup₁, hsup₂, ← minProperDist_sum hG hH w₁' w₂']
  exact Finset.le_sup hmem

/-- The palette radius of a profile `m` on `G ⊕g H` equals the maximum of
`paletteRadius G k a + paletteRadius H k c` over all decompositions `a + c = m`. -/
theorem paletteRadius_sum_eq_sup {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.Colorable k) (hH : H.Colorable k) (m : Fin k → ℕ) :
    paletteRadius (G ⊕g H) k m =
      ((allProfiles G k ×ˢ allProfiles H k).filter fun ac ↦ ac.1 + ac.2 = m).sup
        fun ac ↦ paletteRadius G k ac.1 + paletteRadius H k ac.2 := by
  let f : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun ac ↦ paletteRadius G k ac.1 + paletteRadius H k ac.2
  change paletteRadius (G ⊕g H) k m =
    ((allProfiles G k ×ˢ allProfiles H k).filter fun ac ↦ ac.1 + ac.2 = m).sup f
  apply le_antisymm
  · refine Finset.sup_le fun w hw ↦ ?_
    have hwm : profile w = m := (mem_wordClass_iff (G ⊕g H) k m w).mp hw
    let a : Fin k → ℕ := profile (w ∘ Sum.inl)
    let c : Fin k → ℕ := profile (w ∘ Sum.inr)
    have hw_elim : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      ext (v | u) <;> rfl
    have hac : a + c = m := by
      rw [← hwm, hw_elim, profile_sumElim]
    have hmem_filt :
        (a, c) ∈ (allProfiles G k ×ˢ allProfiles H k).filter fun ac ↦ ac.1 + ac.2 = m :=
      mem_filter.mpr ⟨mem_product.mpr ⟨(mem_allProfiles_iff_exists G k a).mpr ⟨_, rfl⟩,
        (mem_allProfiles_iff_exists H k c).mpr ⟨_, rfl⟩⟩, hac⟩
    have hdist_w : minProperDist (G ⊕g H) k w =
        minProperDist G k (w ∘ Sum.inl) + minProperDist H k (w ∘ Sum.inr) := by
      rw [← minProperDist_sum hG hH (w ∘ Sum.inl) (w ∘ Sum.inr), ← hw_elim]
    calc minProperDist (G ⊕g H) k w
        = minProperDist G k (w ∘ Sum.inl) + minProperDist H k (w ∘ Sum.inr) := hdist_w
      _ ≤ f (a, c) :=
            Nat.add_le_add minProperDist_le_paletteRadius minProperDist_le_paletteRadius
      _ ≤ ((allProfiles G k ×ˢ allProfiles H k).filter fun ac ↦ ac.1 + ac.2 = m).sup f :=
            Finset.le_sup (f := f) hmem_filt
  · refine Finset.sup_le fun ac hac ↦ ?_
    rcases mem_filter.mp hac with ⟨hprod, rfl⟩
    rcases mem_product.mp hprod with ⟨ha, hc⟩
    exact paletteRadius_add_le_paletteRadius_sum hG hH ha hc

end DisjointUnionProfiles

/-! ### Transfer surplus and the weak transfer theorem (Section 4.1) -/

section TransferSurplus

/-- **Definition 4.2**: the transfer surplus
$$\Delta_{J,k}(\boldsymbol\delta) = \max_{\substack{\mathbf p \in \mathcal M_k(J) \\ \mathbf p +
\boldsymbol\delta \ge \mathbf 0}} \rho_{J,k}(\mathbf p + \boldsymbol\delta) - \beta_k(J)
\in \mathbb Z \cup \{-\infty\}.$$ -/
noncomputable def transferSurplus {V : Type*} [Fintype V] (J : SimpleGraph V) (k : ℕ)
    (δ : Fin k → ℤ) : WithBot ℤ :=
  ((feasibleProfilesOf J k).filter fun p ↦ ∀ i : Fin k, 0 ≤ (p i : ℤ) + δ i).sup fun p ↦
    (((paletteRadius J k fun i ↦ ((p i : ℤ) + δ i).toNat : ℤ) -
      (paletteWeakVillainy J k : ℤ)) : WithBot ℤ)

lemma transferSurplus_def {V : Type*} [Fintype V] (J : SimpleGraph V) (k : ℕ) (δ : Fin k → ℤ) :
    transferSurplus J k δ =
      ((feasibleProfilesOf J k).filter fun p ↦ ∀ i : Fin k, 0 ≤ (p i : ℤ) + δ i).sup fun p ↦
        (((paletteRadius J k fun i ↦ ((p i : ℤ) + δ i).toNat : ℤ) -
          (paletteWeakVillainy J k : ℤ)) : WithBot ℤ) := rfl

lemma le_transferSurplus_of_mem {V : Type*} [Fintype V] {J : SimpleGraph V} {k : ℕ}
    {δ : Fin k → ℤ} {p : Fin k → ℕ} (hp : p ∈ feasibleProfilesOf J k)
    (hpδ : ∀ i : Fin k, 0 ≤ (p i : ℤ) + δ i) :
    (((paletteRadius J k fun i ↦ ((p i : ℤ) + δ i).toNat : ℤ) -
      (paletteWeakVillainy J k : ℤ)) : WithBot ℤ) ≤ transferSurplus J k δ := by
  let g : (Fin k → ℕ) → WithBot ℤ := fun q ↦
    (((paletteRadius J k fun i ↦ ((q i : ℤ) + δ i).toNat : ℤ) -
      (paletteWeakVillainy J k : ℤ)) : WithBot ℤ)
  exact Finset.le_sup (f := g) (mem_filter.mpr ⟨hp, hpδ⟩)

lemma transferSurplus_le_iff {V : Type*} [Fintype V] {J : SimpleGraph V} {k : ℕ}
    {δ : Fin k → ℤ} {z : WithBot ℤ} :
    transferSurplus J k δ ≤ z ↔
      ∀ p ∈ feasibleProfilesOf J k, (∀ i : Fin k, 0 ≤ (p i : ℤ) + δ i) →
        (((paletteRadius J k fun i ↦ ((p i : ℤ) + δ i).toNat : ℤ) -
          (paletteWeakVillainy J k : ℤ)) : WithBot ℤ) ≤ z := by
  simp only [transferSurplus_def, Finset.sup_le_iff, mem_filter, and_imp]

lemma transferSurplus_eq_bot_iff {V : Type*} [Fintype V] (J : SimpleGraph V) (k : ℕ)
    (δ : Fin k → ℤ) :
    transferSurplus J k δ = ⊥ ↔
      ∀ p ∈ feasibleProfilesOf J k, ¬ ∀ i : Fin k, 0 ≤ (p i : ℤ) + δ i := by
  rw [← le_bot_iff, transferSurplus_le_iff]
  constructor
  · intro h p hp hpδ
    exact absurd (h p hp hpδ) (by simp)
  · intro h p hp hpδ
    exact absurd hpδ (h p hp)

/-- At zero transfer $\boldsymbol\delta = \mathbf 0$, $\Delta_{J,k}(\mathbf 0) = 0$ whenever $J$
is $k$-colorable. -/
@[simp]
theorem transferSurplus_zero {V : Type*} [Fintype V] {J : SimpleGraph V} {k : ℕ}
    (hJ : J.Colorable k) :
    transferSurplus J k 0 = 0 := by
  apply le_antisymm
  · rw [transferSurplus_le_iff]
    intro p hp _
    have hpeq : (fun i : Fin k ↦ ((p i : ℤ) + (0 : Fin k → ℤ) i).toNat) = p := by
      ext i; simp
    rw [hpeq]
    have hrad : paletteRadius J k p ≤ paletteWeakVillainy J k :=
      paletteRadius_le_paletteWeakVillainy hp
    exact WithBot.coe_le_coe.mpr (by omega)
  · obtain ⟨p₀, hp₀⟩ := (feasibleProfilesOf_nonempty_iff J k).mpr hJ
    obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup' ⟨p₀, hp₀⟩ (paletteRadius J k)
    have hrad : paletteRadius J k p = paletteWeakVillainy J k :=
      hpmax.symm.trans (Finset.sup'_eq_sup ⟨p₀, hp₀⟩ (paletteRadius J k))
    have hpeq : (fun i : Fin k ↦ ((p i : ℤ) + (0 : Fin k → ℤ) i).toNat) = p := by
      ext i; simp
    calc (0 : WithBot ℤ)
        = (((paletteRadius J k fun i ↦ ((p i : ℤ) + (0 : Fin k → ℤ) i).toNat : ℤ) -
            (paletteWeakVillainy J k : ℤ)) : WithBot ℤ) := by
          rw [hpeq, hrad]; simp
      _ ≤ transferSurplus J k 0 := le_transferSurplus_of_mem hp (fun i ↦ by simp)

/-- Every zero-sum transfer surplus is bounded above by the palette defect
$\varepsilon_k(J) = F_k(J) - \beta_k(J)$. -/
theorem transferSurplus_le_paletteDefect {V : Type*} [Fintype V] (J : SimpleGraph V) (k : ℕ)
    {δ : Fin k → ℤ} (hδ : ∑ i : Fin k, δ i = 0) :
    transferSurplus J k δ ≤ (paletteDefect J k : ℤ) := by
  rw [transferSurplus_le_iff]
  intro p hp hpδ
  let a : Fin k → ℕ := fun i ↦ ((p i : ℤ) + δ i).toNat
  have ha_sum_int : ((∑ i : Fin k, a i : ℕ) : ℤ) = (Fintype.card V : ℤ) := by
    rw [Nat.cast_sum]
    have hcoord : ∀ i : Fin k, (a i : ℤ) = (p i : ℤ) + δ i := fun i ↦ Int.toNat_of_nonneg (hpδ i)
    simp_rw [hcoord, Finset.sum_add_distrib, hδ, add_zero]
    rw [← Nat.cast_sum,
      sum_eq_card_of_mem_allProfiles (feasibleProfilesOf_subset_allProfiles J k hp)]
  have ha_mem : a ∈ allProfiles J k :=
    mem_allProfiles_of_sum_eq J (Nat.cast_injective ha_sum_int)
  have hrad : paletteRadius J k (fun i ↦ ((p i : ℤ) + δ i).toNat) ≤ fixingNumber J k :=
    paletteRadius_le_fixingNumber ha_mem
  have hβF : paletteWeakVillainy J k ≤ fixingNumber J k :=
    paletteWeakVillainy_le_fixingNumber J k
  have hdef : (paletteDefect J k : ℤ) = (fixingNumber J k : ℤ) - (paletteWeakVillainy J k : ℤ) :=
    Int.ofNat_sub hβF
  apply WithBot.coe_le_coe.mpr
  omega

/-- Finite bounding box of zero-sum transfer vectors $\boldsymbol\delta \in \mathbb Z^k$ on
`V ⊕ W`. -/
def validTransfers (V W : Type*) [Fintype V] [Fintype W] (k : ℕ) :
    Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k ↦
    (univ : Finset (Fin (Fintype.card V + Fintype.card W + 1))).image
      fun n : Fin (Fintype.card V + Fintype.card W + 1) ↦
        (n.1 : ℤ) - (Fintype.card V : ℤ)).filter fun δ ↦ ∑ i, δ i = 0

lemma zero_mem_validTransfers (V W : Type*) [Fintype V] [Fintype W] (k : ℕ) :
    (0 : Fin k → ℤ) ∈ validTransfers V W k := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ mem_image.mpr ?_, by simp⟩
  exact ⟨⟨Fintype.card V, by omega⟩, mem_univ _, by simp⟩

/-- Maximum transfer surplus
$$T_k(G, H) = \max_{\boldsymbol\delta : \sum_i \delta_i = 0}
\bigl(\Delta_{G,k}(\boldsymbol\delta) + \Delta_{H,k}(-\boldsymbol\delta)\bigr)
\in \mathbb Z \cup \{-\infty\}.$$ -/
noncomputable def maxTransferSurplus {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) : WithBot ℤ :=
  (validTransfers V W k).sup fun δ ↦ transferSurplus G k δ + transferSurplus H k (-δ)

/-- Natural-number value of $T_k(G, H)$ (defaulting to `0` if `⊥`). -/
noncomputable def maxTransferSurplusNat {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) : ℕ :=
  ((maxTransferSurplus G H k).unbotD 0).toNat

private lemma withBot_add_le_add {a b c d : WithBot ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d := by
  cases a with
  | bot => simp
  | coe a =>
    cases c with
    | bot => simp
    | coe c =>
      cases b with
      | bot => exact absurd hab (by simp)
      | coe b =>
        cases d with
        | bot => exact absurd hcd (by simp)
        | coe d =>
          rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
          exact add_le_add (WithBot.coe_le_coe.mp hab) (WithBot.coe_le_coe.mp hcd)

private lemma withBot_coe_add_le_coe_iff (a c : ℤ) (z : WithBot ℤ) :
    (a : WithBot ℤ) + z ≤ (c : WithBot ℤ) ↔ z ≤ ((c - a : ℤ) : WithBot ℤ) := by
  cases z with
  | bot => simp
  | coe w =>
    rw [← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe]
    omega

/-- Every zero-sum vector $\boldsymbol\delta \in \mathbb Z^k$ satisfies
$\Delta_{G,k}(\boldsymbol\delta) + \Delta_{H,k}(-\boldsymbol\delta) \le T_k(G, H)$. -/
theorem le_maxTransferSurplus_of_sum_eq_zero {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ)
    {δ : Fin k → ℤ} (hδ : ∑ i : Fin k, δ i = 0) :
    transferSurplus G k δ + transferSurplus H k (-δ) ≤ maxTransferSurplus G H k := by
  by_cases hmem : δ ∈ validTransfers V W k
  · exact Finset.le_sup
      (f := fun δ' : Fin k → ℤ ↦ transferSurplus G k δ' + transferSurplus H k (-δ')) hmem
  · have hnotbox : ∃ i : Fin k, δ i < -(Fintype.card V : ℤ) ∨ (Fintype.card W : ℤ) < δ i := by
      by_contra hall
      push Not at hall
      refine hmem (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hδ⟩)
      rw [mem_image]
      obtain ⟨h1, h2⟩ := hall i
      let idx : Fin (Fintype.card V + Fintype.card W + 1) :=
        ⟨(δ i + Fintype.card V).toNat, by omega⟩
      refine ⟨idx, mem_univ idx, ?_⟩
      dsimp only [idx]
      omega
    rcases hnotbox with ⟨i, hlow | hhigh⟩
    · have hbot : transferSurplus G k δ = ⊥ := by
        rw [transferSurplus_eq_bot_iff]
        intro p hp hpδ
        have hp_le : (p i : ℤ) ≤ Fintype.card V := by
          exact_mod_cast (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (p j)) (mem_univ i)).trans_eq
            (sum_eq_card_of_mem_allProfiles (feasibleProfilesOf_subset_allProfiles G k hp))
        have := hpδ i
        omega
      rw [hbot, WithBot.bot_add]
      exact bot_le
    · have hbot : transferSurplus H k (-δ) = ⊥ := by
        rw [transferSurplus_eq_bot_iff]
        intro q hq hqδ
        have hq_le : (q i : ℤ) ≤ Fintype.card W := by
          exact_mod_cast (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (q j)) (mem_univ i)).trans_eq
            (sum_eq_card_of_mem_allProfiles (feasibleProfilesOf_subset_allProfiles H k hq))
        have := hqδ i
        simp only [Pi.neg_apply] at this
        omega
      rw [hbot, WithBot.add_bot]
      exact bot_le

theorem maxTransferSurplus_le_iff {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (z : WithBot ℤ) :
    maxTransferSurplus G H k ≤ z ↔
      ∀ δ : Fin k → ℤ, ∑ i : Fin k, δ i = 0 →
        transferSurplus G k δ + transferSurplus H k (-δ) ≤ z := by
  constructor
  · intro h δ hδ
    exact (le_maxTransferSurplus_of_sum_eq_zero G H k hδ).trans h
  · intro h
    refine Finset.sup_le fun δ hδ ↦ ?_
    exact h δ (mem_filter.mp hδ).2

/-- $0 \le T_k(G, H)$ whenever $G$ and $H$ are $k$-colorable. -/
theorem zero_le_maxTransferSurplus {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.Colorable k) (hH : H.Colorable k) :
    (0 : WithBot ℤ) ≤ maxTransferSurplus G H k := by
  have h0 : transferSurplus G k 0 + transferSurplus H k (-0) = (0 : WithBot ℤ) := by
    rw [neg_zero, transferSurplus_zero hG, transferSurplus_zero hH]
    rfl
  rw [← h0]
  exact le_maxTransferSurplus_of_sum_eq_zero G H k (by simp)

/-- $T_k(G, H) \le \varepsilon_k(G) + \varepsilon_k(H)$ for all graphs $G, H$. -/
theorem maxTransferSurplus_le_paletteDefect_add {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    maxTransferSurplus G H k ≤ ((paletteDefect G k : ℤ) + (paletteDefect H k : ℤ) : WithBot ℤ) := by
  rw [maxTransferSurplus_le_iff]
  intro δ hδ
  have hneg : ∑ i : Fin k, (-δ) i = 0 := by simp [hδ]
  exact withBot_add_le_add (transferSurplus_le_paletteDefect G k hδ)
    (transferSurplus_le_paletteDefect H k hneg)

lemma coe_maxTransferSurplusNat {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.Colorable k) (hH : H.Colorable k) :
    ((maxTransferSurplusNat G H k : ℤ) : WithBot ℤ) = maxTransferSurplus G H k := by
  have hlo := zero_le_maxTransferSurplus hG hH
  cases hT : maxTransferSurplus G H k with
  | bot =>
    rw [hT] at hlo
    exact absurd hlo (by simp)
  | coe z =>
    rw [hT] at hlo
    have hz : 0 ≤ z := WithBot.coe_le_coe.mp hlo
    simp [maxTransferSurplusNat, hT, Int.toNat_of_nonneg hz]

theorem maxTransferSurplusNat_le_paletteDefect_add {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.Colorable k) (hH : H.Colorable k) :
    maxTransferSurplusNat G H k ≤ paletteDefect G k + paletteDefect H k := by
  have h := maxTransferSurplus_le_paletteDefect_add G H k
  rw [← coe_maxTransferSurplusNat hG hH, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  exact_mod_cast h

/-- **Theorem 4.3**: for $k$-colorable graphs $G$ and $H$,
$$\beta_k(G \sqcup H) = \beta_k(G) + \beta_k(H) + T_k(G, H).$$ -/
theorem paletteWeakVillainy_sum_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.Colorable k) (hH : H.Colorable k) :
    ((paletteWeakVillainy (G ⊕g H) k : ℤ) : WithBot ℤ) =
      ((paletteWeakVillainy G k : ℤ) : WithBot ℤ) +
        ((paletteWeakVillainy H k : ℤ) : WithBot ℤ) + maxTransferSurplus G H k := by
  apply le_antisymm
  · rw [← coe_maxTransferSurplusNat hG hH, ← WithBot.coe_add, ← WithBot.coe_add,
      WithBot.coe_le_coe]
    norm_cast
    refine Finset.sup_le fun m hm ↦ ?_
    obtain ⟨p, hp, q, hq, hpq⟩ := (feasibleProfilesOf_sum G H k m).mp hm
    rw [paletteRadius_sum_eq_sup hG hH m]
    refine Finset.sup_le fun ac hac ↦ ?_
    rcases mem_filter.mp hac with ⟨hprod, hsum_ac⟩
    rcases mem_product.mp hprod with ⟨ha, hc⟩
    let δ : Fin k → ℤ := fun i ↦ (ac.1 i : ℤ) - (p i : ℤ)
    have hδ_sum : ∑ i : Fin k, δ i = 0 := by
      simp only [δ, Finset.sum_sub_distrib, ← Nat.cast_sum,
        sum_eq_card_of_mem_allProfiles ha,
        sum_eq_card_of_mem_allProfiles (feasibleProfilesOf_subset_allProfiles G k hp), sub_self]
    have hpδ : ∀ i : Fin k, 0 ≤ (p i : ℤ) + δ i := fun i ↦ by
      have : (p i : ℤ) + δ i = (ac.1 i : ℤ) := by dsimp [δ]; ring
      rw [this]; exact Nat.cast_nonneg _
    have hqδ : ∀ i : Fin k, 0 ≤ (q i : ℤ) + (-δ) i := fun i ↦ by
      have hcoord : (ac.1 i : ℤ) + (ac.2 i : ℤ) = (p i : ℤ) + (q i : ℤ) := by
        exact_mod_cast congrFun (hsum_ac.trans hpq.symm) i
      have : (q i : ℤ) + (-δ) i = (ac.2 i : ℤ) := by
        simp only [Pi.neg_apply, δ]; linarith
      rw [this]; exact Nat.cast_nonneg _
    have hp_toNat : (fun i : Fin k ↦ ((p i : ℤ) + δ i).toNat) = ac.1 := by
      ext i
      have : (p i : ℤ) + δ i = (ac.1 i : ℤ) := by dsimp [δ]; ring
      simp [this]
    have hq_toNat : (fun i : Fin k ↦ ((q i : ℤ) + (-δ) i).toNat) = ac.2 := by
      ext i
      have hcoord : (ac.1 i : ℤ) + (ac.2 i : ℤ) = (p i : ℤ) + (q i : ℤ) := by
        exact_mod_cast congrFun (hsum_ac.trans hpq.symm) i
      have hq_eq : (q i : ℤ) + (-δ) i = (ac.2 i : ℤ) := by
        simp only [Pi.neg_apply, δ]; linarith
      simp only [hq_eq, Int.toNat_natCast]
    have hG_le := le_transferSurplus_of_mem hp hpδ
    rw [hp_toNat] at hG_le
    have hH_le := le_transferSurplus_of_mem hq hqδ
    rw [hq_toNat] at hH_le
    have hsum_le : (((paletteRadius G k ac.1 : ℤ) - (paletteWeakVillainy G k : ℤ) +
        ((paletteRadius H k ac.2 : ℤ) - (paletteWeakVillainy H k : ℤ))) : WithBot ℤ) ≤
        ((maxTransferSurplusNat G H k : ℤ) : WithBot ℤ) := by
      rw [WithBot.coe_add, coe_maxTransferSurplusNat hG hH]
      exact (withBot_add_le_add hG_le hH_le).trans
        (le_maxTransferSurplus_of_sum_eq_zero G H k hδ_sum)
    have hsum_int := WithBot.coe_le_coe.mp hsum_le
    omega
  · rw [← WithBot.coe_add, withBot_coe_add_le_coe_iff, maxTransferSurplus_le_iff]
    intro δ hδ
    have hneg : ∑ i : Fin k, (-δ) i = 0 := by simp [hδ]
    cases hG_val : transferSurplus G k δ with
    | bot => simp
    | coe zG =>
      cases hH_val : transferSurplus H k (-δ) with
      | bot => simp
      | coe zH =>
        rw [← WithBot.coe_add, WithBot.coe_le_coe]
        have hG_nonempty : ((feasibleProfilesOf G k).filter
            fun p ↦ ∀ i : Fin k, 0 ≤ (p i : ℤ) + δ i).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [transferSurplus_def, hemp, Finset.sup_empty] at hG_val
          cases hG_val
        have hH_nonempty : ((feasibleProfilesOf H k).filter
            fun q ↦ ∀ i : Fin k, 0 ≤ (q i : ℤ) + (-δ) i).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [transferSurplus_def, hemp, Finset.sup_empty] at hH_val
          cases hH_val
        obtain ⟨p, hp_filt, hp_max⟩ := Finset.exists_mem_eq_sup' hG_nonempty
          (fun p ↦ (((paletteRadius G k fun i ↦ ((p i : ℤ) + δ i).toNat : ℤ) -
            (paletteWeakVillainy G k : ℤ)) : WithBot ℤ))
        obtain ⟨q, hq_filt, hq_max⟩ := Finset.exists_mem_eq_sup' hH_nonempty
          (fun q ↦ (((paletteRadius H k fun i ↦ ((q i : ℤ) + (-δ) i).toNat : ℤ) -
            (paletteWeakVillainy H k : ℤ)) : WithBot ℤ))
        have hzG : (((paletteRadius G k fun i ↦ ((p i : ℤ) + δ i).toNat : ℤ) -
            (paletteWeakVillainy G k : ℤ)) : WithBot ℤ) = (zG : WithBot ℤ) :=
          hp_max.symm.trans ((Finset.sup'_eq_sup hG_nonempty _).trans
            ((transferSurplus_def G k δ).symm.trans hG_val))
        have hzH : (((paletteRadius H k fun i ↦ ((q i : ℤ) + (-δ) i).toNat : ℤ) -
            (paletteWeakVillainy H k : ℤ)) : WithBot ℤ) = (zH : WithBot ℤ) :=
          hq_max.symm.trans ((Finset.sup'_eq_sup hH_nonempty _).trans
            ((transferSurplus_def H k (-δ)).symm.trans hH_val))
        rw [WithBot.coe_inj] at hzG hzH
        rcases mem_filter.mp hp_filt with ⟨hp, hpδ⟩
        rcases mem_filter.mp hq_filt with ⟨hq, hqδ⟩
        let a : Fin k → ℕ := fun i ↦ ((p i : ℤ) + δ i).toNat
        let c : Fin k → ℕ := fun i ↦ ((q i : ℤ) + (-δ) i).toNat
        have ha_mem : a ∈ allProfiles G k := by
          refine mem_allProfiles_of_sum_eq G (Nat.cast_injective (R := ℤ) ?_)
          rw [Nat.cast_sum]
          have hcoord : ∀ i : Fin k, (a i : ℤ) = (p i : ℤ) + δ i :=
            fun i ↦ Int.toNat_of_nonneg (hpδ i)
          simp_rw [hcoord, Finset.sum_add_distrib, hδ, add_zero]
          rw [← Nat.cast_sum,
            sum_eq_card_of_mem_allProfiles (feasibleProfilesOf_subset_allProfiles G k hp)]
        have hc_mem : c ∈ allProfiles H k := by
          refine mem_allProfiles_of_sum_eq H (Nat.cast_injective (R := ℤ) ?_)
          rw [Nat.cast_sum]
          have hcoord : ∀ i : Fin k, (c i : ℤ) = (q i : ℤ) + (-δ) i :=
            fun i ↦ Int.toNat_of_nonneg (hqδ i)
          simp_rw [hcoord, Finset.sum_add_distrib, hneg, add_zero]
          rw [← Nat.cast_sum,
            sum_eq_card_of_mem_allProfiles (feasibleProfilesOf_subset_allProfiles H k hq)]
        have hac_eq : a + c = p + q := by
          ext i
          have h1 : (a i : ℤ) = (p i : ℤ) + δ i := Int.toNat_of_nonneg (hpδ i)
          have h2 : (c i : ℤ) = (q i : ℤ) + (-δ) i := Int.toNat_of_nonneg (hqδ i)
          have h3 : ((a + c) i : ℤ) = ((p + q) i : ℤ) := by
            simp only [Pi.add_apply, Nat.cast_add, h1, h2, Pi.neg_apply]
            ring
          exact Nat.cast_injective h3
        have hpq_feas : p + q ∈ feasibleProfilesOf (G ⊕g H) k :=
          (feasibleProfilesOf_sum G H k (p + q)).mpr ⟨p, hp, q, hq, rfl⟩
        have hrad_le : paletteRadius G k a + paletteRadius H k c ≤
            paletteWeakVillainy (G ⊕g H) k := by
          calc paletteRadius G k a + paletteRadius H k c
              ≤ paletteRadius (G ⊕g H) k (a + c) :=
                paletteRadius_add_le_paletteRadius_sum hG hH ha_mem hc_mem
            _ = paletteRadius (G ⊕g H) k (p + q) := by rw [hac_eq]
            _ ≤ paletteWeakVillainy (G ⊕g H) k :=
                paletteRadius_le_paletteWeakVillainy hpq_feas
        change (paletteRadius G k a : ℤ) - (paletteWeakVillainy G k : ℤ) = zG at hzG
        change (paletteRadius H k c : ℤ) - (paletteWeakVillainy H k : ℤ) = zH at hzH
        omega

/-- Natural-number form of **Theorem 4.3**:
$\beta_k(G \sqcup H) = \beta_k(G) + \beta_k(H) + T_k(G, H)$. -/
theorem paletteWeakVillainy_sum_eq_nat {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.Colorable k) (hH : H.Colorable k) :
    paletteWeakVillainy (G ⊕g H) k =
      paletteWeakVillainy G k + paletteWeakVillainy H k + maxTransferSurplusNat G H k := by
  have h := paletteWeakVillainy_sum_eq hG hH
  rw [← coe_maxTransferSurplusNat hG hH, ← WithBot.coe_add, ← WithBot.coe_add,
    WithBot.coe_inj] at h
  exact_mod_cast h

private lemma nonempty_of_chromaticNumber_eq {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : G.chromaticNumber = k) (hk1 : 1 ≤ k) : Nonempty V := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hc0 : G.Colorable 0 := ⟨Coloring.mk isEmptyElim fun {u} ↦ isEmptyElim u⟩
  have hle : G.chromaticNumber ≤ 0 := hc0.chromaticNumber_le.trans_eq (by simp)
  rw [hk] at hle
  have : k ≤ 0 := Nat.cast_le.mp hle
  omega

private lemma colorable_of_chromaticNumber_eq {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : G.chromaticNumber = k) : G.Colorable k :=
  chromaticNumber_le_iff_colorable.mp hk.le

/-- **Corollary 4.4 (equal chromatic numbers)**: when
$\chi(G) = \chi(H) = k \ge 1$, $B_{\mathrm w}(G \sqcup H) = B_{\mathrm w}(G) + B_{\mathrm w}(H)$
if and only if $\Delta_{G,k}(\boldsymbol\delta) + \Delta_{H,k}(-\boldsymbol\delta) \le 0$ for
every zero-sum $\boldsymbol\delta \in \mathbb Z^k$. -/
theorem weakVillainy_sum_eq_iff_equal_chromaticNumber {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.chromaticNumber = k) (hH : H.chromaticNumber = k) (hk : 1 ≤ k) :
    weakVillainy (G ⊕g H) = weakVillainy G + weakVillainy H ↔
      ∀ δ : Fin k → ℤ, ∑ i : Fin k, δ i = 0 →
        transferSurplus G k δ + transferSurplus H k (-δ) ≤ 0 := by
  have : Nonempty V := nonempty_of_chromaticNumber_eq hG hk
  have : Nonempty W := nonempty_of_chromaticNumber_eq hH hk
  have hGc : G.Colorable k := colorable_of_chromaticNumber_eq hG
  have hHc : H.Colorable k := colorable_of_chromaticNumber_eq hH
  have hGH : (G ⊕g H).chromaticNumber = k := by
    rw [chromaticNumber_sum, hG, hH, max_self]
  have hGw : weakVillainy G = paletteWeakVillainy G k := by
    rw [← paletteWeakVillainy_chromaticNumber G, hG, ENat.toNat_natCast]
  have hHw : weakVillainy H = paletteWeakVillainy H k := by
    rw [← paletteWeakVillainy_chromaticNumber H, hH, ENat.toNat_natCast]
  have hGHw : weakVillainy (G ⊕g H) = paletteWeakVillainy (G ⊕g H) k := by
    rw [← paletteWeakVillainy_chromaticNumber (G ⊕g H), hGH, ENat.toNat_natCast]
  rw [hGw, hHw, hGHw, paletteWeakVillainy_sum_eq_nat hGc hHc, ← maxTransferSurplus_le_iff]
  constructor
  · intro heq
    have hT0 : maxTransferSurplusNat G H k = 0 := by omega
    rw [← coe_maxTransferSurplusNat hGc hHc, hT0]
    rfl
  · intro hle
    have h0 := zero_le_maxTransferSurplus hGc hHc
    have hT0 : maxTransferSurplus G H k = 0 := le_antisymm hle h0
    have hTnat : maxTransferSurplusNat G H k = 0 := by
      simp [maxTransferSurplusNat, hT0]
    omega

/-- **Corollary 4.4 (sufficient condition)**: if
$\chi(G) = \chi(H) = k \ge 1$ and $F_k(G) = B_{\mathrm w}(G)$, $F_k(H) = B_{\mathrm w}(H)$, then
$B_{\mathrm w}(G \sqcup H) = B_{\mathrm w}(G) + B_{\mathrm w}(H)$. -/
theorem weakVillainy_sum_eq_of_fixingNumber_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : G.chromaticNumber = k) (hH : H.chromaticNumber = k) (hk : 1 ≤ k)
    (hFG : fixingNumber G k = weakVillainy G) (hFH : fixingNumber H k = weakVillainy H) :
    weakVillainy (G ⊕g H) = weakVillainy G + weakVillainy H := by
  have : Nonempty V := nonempty_of_chromaticNumber_eq hG hk
  have : Nonempty W := nonempty_of_chromaticNumber_eq hH hk
  have hGw : weakVillainy G = paletteWeakVillainy G k := by
    rw [← paletteWeakVillainy_chromaticNumber G, hG, ENat.toNat_natCast]
  have hHw : weakVillainy H = paletteWeakVillainy H k := by
    rw [← paletteWeakVillainy_chromaticNumber H, hH, ENat.toNat_natCast]
  have hdG : paletteDefect G k = 0 := Nat.sub_eq_zero_of_le (hFG.trans hGw).le
  have hdH : paletteDefect H k = 0 := Nat.sub_eq_zero_of_le (hFH.trans hHw).le
  rw [weakVillainy_sum_eq_iff_equal_chromaticNumber hG hH hk, ← maxTransferSurplus_le_iff]
  have h := maxTransferSurplus_le_paletteDefect_add G H k
  simpa [hdG, hdH] using h

/-- The signed palette correction
$\Gamma_k(G, H) = B_{\mathrm w}(G) + B_{\mathrm w}(H) - \beta_k(G) - \beta_k(H) \in \mathbb Z$. -/
noncomputable def paletteCorrection {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) : ℤ :=
  (weakVillainy G : ℤ) + (weakVillainy H : ℤ) -
    (paletteWeakVillainy G k : ℤ) - (paletteWeakVillainy H k : ℤ)

private lemma colorable_max_chromaticNumber_left {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG_top : G.chromaticNumber ≠ ⊤) :
    G.Colorable (max G.chromaticNumber.toNat H.chromaticNumber.toNat) :=
  (colorable_of_chromaticNumber_ne_top hG_top).mono
    (Nat.le_max_left G.chromaticNumber.toNat H.chromaticNumber.toNat)

private lemma colorable_max_chromaticNumber_right {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hH_top : H.chromaticNumber ≠ ⊤) :
    H.Colorable (max G.chromaticNumber.toNat H.chromaticNumber.toNat) :=
  (colorable_of_chromaticNumber_ne_top hH_top).mono
    (Nat.le_max_right G.chromaticNumber.toNat H.chromaticNumber.toNat)

private lemma chromaticNumber_sum_toNat {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG_top : G.chromaticNumber ≠ ⊤) (hH_top : H.chromaticNumber ≠ ⊤) :
    (G ⊕g H).chromaticNumber.toNat = max G.chromaticNumber.toNat H.chromaticNumber.toNat := by
  have hmax : max (G.chromaticNumber.toNat : ℕ∞) (H.chromaticNumber.toNat : ℕ∞) =
      ((max G.chromaticNumber.toNat H.chromaticNumber.toNat : ℕ) : ℕ∞) := by
    cases le_total G.chromaticNumber.toNat H.chromaticNumber.toNat with
    | inl h => simp [max_eq_right h, Nat.cast_le.mpr h]
    | inr h => simp [max_eq_left h, Nat.cast_le.mpr h]
  conv_lhs =>
    rw [chromaticNumber_sum, ← ENat.natCast_toNat hG_top, ← ENat.natCast_toNat hH_top,
      hmax, ENat.toNat_natCast]

/-- **Corollary 4.4 (general chromatic numbers)**: for
finite graphs $G, H$ with $H$ nonempty and $k = \max\{\chi(G), \chi(H)\}$,
$$B_{\mathrm w}(G \sqcup H) - B_{\mathrm w}(G) - B_{\mathrm w}(H) = T_k(G, H) - \Gamma_k(G, H).$$ -/
theorem weakVillainy_sum_sub_eq {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    let k := max G.chromaticNumber.toNat H.chromaticNumber.toNat
    (weakVillainy (G ⊕g H) : ℤ) - (weakVillainy G : ℤ) - (weakVillainy H : ℤ) =
      (maxTransferSurplusNat G H k : ℤ) - paletteCorrection G H k := by
  intro k
  have hG_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  have hH_top : H.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) H.chromaticNumber_le_card
  have hGc : G.Colorable k := colorable_max_chromaticNumber_left hG_top
  have hHc : H.Colorable k := colorable_max_chromaticNumber_right hH_top
  have hGHw : weakVillainy (G ⊕g H) = paletteWeakVillainy (G ⊕g H) k := by
    rw [← paletteWeakVillainy_chromaticNumber (G ⊕g H),
      chromaticNumber_sum_toNat hG_top hH_top]
  rw [hGHw, paletteWeakVillainy_sum_eq_nat hGc hHc, paletteCorrection]
  push_cast
  ring

/-- Superadditivity criterion in **Corollary 4.4**:
$B_{\mathrm w}(G \sqcup H) \ge B_{\mathrm w}(G) + B_{\mathrm w}(H)$ iff
$T_k(G, H) \ge \Gamma_k(G, H)$. -/
theorem weakVillainy_sum_superadditive_iff {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    let k := max G.chromaticNumber.toNat H.chromaticNumber.toNat
    weakVillainy G + weakVillainy H ≤ weakVillainy (G ⊕g H) ↔
      paletteCorrection G H k ≤ (maxTransferSurplusNat G H k : ℤ) := by
  intro k
  have h : (weakVillainy (G ⊕g H) : ℤ) - (weakVillainy G : ℤ) - (weakVillainy H : ℤ) =
      (maxTransferSurplusNat G H k : ℤ) - paletteCorrection G H k :=
    weakVillainy_sum_sub_eq G H
  omega

/-- Equality criterion in **Corollary 4.4**:
$B_{\mathrm w}(G \sqcup H) = B_{\mathrm w}(G) + B_{\mathrm w}(H)$ iff
$T_k(G, H) = \Gamma_k(G, H)$. -/
theorem weakVillainy_sum_eq_iff_general {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    let k := max G.chromaticNumber.toNat H.chromaticNumber.toNat
    weakVillainy (G ⊕g H) = weakVillainy G + weakVillainy H ↔
      (maxTransferSurplusNat G H k : ℤ) = paletteCorrection G H k := by
  intro k
  have h : (weakVillainy (G ⊕g H) : ℤ) - (weakVillainy G : ℤ) - (weakVillainy H : ℤ) =
      (maxTransferSurplusNat G H k : ℤ) - paletteCorrection G H k :=
    weakVillainy_sum_sub_eq G H
  omega

end TransferSurplus

/-! ### Repeated copies and the fixing number (Section 4.2, first half) -/

section RepeatedCopies

/-- The disjoint union $mG$ of $m$ copies of `G`, realized on `Fin m × V`. -/
@[simps]
def repGraph (m : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin m × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, G.adj_symm h.2⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.2 h.2⟩

/-- One copy `repGraph 1 G` is isomorphic to `G`. -/
def repGraph_one_iso {V : Type*} (G : SimpleGraph V) : repGraph 1 G ≃g G where
  toEquiv := Equiv.uniqueProd V (Fin 1)
  map_rel_iff' := by simp

/-- `(m₁ + m₂)` copies of `G` decompose as `repGraph m₁ G ⊕g repGraph m₂ G`. -/
def repGraph_add_iso (m₁ m₂ : ℕ) {V : Type*} (G : SimpleGraph V) :
    repGraph (m₁ + m₂) G ≃g repGraph m₁ G ⊕g repGraph m₂ G where
  toEquiv := (finSumFinEquiv.symm.prodCongr (Equiv.refl V)).trans (Equiv.sumProdDistrib _ _ _)
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    simp only [repGraph_adj, Equiv.coe_trans, Function.comp_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl]
    rw [← finSumFinEquiv.symm.injective.eq_iff]
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
      simp [hi, hj]

/-- `(a * b)` copies of `G` decompose as `a` copies of `repGraph b G`. -/
def repGraph_mul_iso (a b : ℕ) {V : Type*} (G : SimpleGraph V) :
    repGraph (a * b) G ≃g repGraph a (repGraph b G) where
  toEquiv := (finProdFinEquiv.symm.prodCongr (Equiv.refl V)).trans (Equiv.prodAssoc _ _ _)
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    simp only [repGraph_adj, Equiv.coe_trans, Function.comp_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Equiv.prodAssoc_apply, Prod.map_apply, id_eq]
    rw [← finProdFinEquiv.symm.injective.eq_iff, Prod.ext_iff, and_assoc]

/-- If `G` is $k$-colorable, then so is `repGraph m G`. -/
lemma repGraph_colorable {m k : ℕ} {V : Type*} {G : SimpleGraph V} (hc : G.Colorable k) :
    (repGraph m G).Colorable k := by
  obtain ⟨y⟩ := hc
  exact ⟨Coloring.mk (fun x ↦ y x.2) fun hxy ↦ y.valid hxy.2⟩

/-- For $m \ge 1$, $\chi(mG) = \chi(G)$. -/
theorem chromaticNumber_repGraph {m : ℕ} (hm : 1 ≤ m) {V : Type*} (G : SimpleGraph V) :
    (repGraph m G).chromaticNumber = G.chromaticNumber := by
  apply le_antisymm
  · refine chromaticNumber_le_of_forall_imp fun k hk ↦ ?_
    exact repGraph_colorable hk
  · let f : G →g repGraph m G :=
      { toFun := fun v ↦ (⟨0, hm⟩, v)
        map_rel' := fun h ↦ ⟨rfl, h⟩ }
    by_cases hrep : (repGraph m G).chromaticNumber = ⊤
    · simp [hrep]
    · have hc : G.Colorable (repGraph m G).chromaticNumber.toNat :=
        (colorable_of_chromaticNumber_ne_top hrep).of_hom f
      exact hc.chromaticNumber_le.trans_eq (ENat.natCast_toNat hrep)

/-- The profile of a word on `Fin m × V` is the sum of the profiles on the $m$ copies. -/
lemma profile_repGraph {m : ℕ} {V C : Type*} [Fintype V] [DecidableEq C] (w : Fin m × V → C) :
    profile w = ∑ i : Fin m, profile (fun v ↦ w (i, v)) := by
  ext c
  simp only [profile_def, Finset.sum_apply, Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- Proper $k$-coloring profiles of `repGraph m G` are $m$-fold sums of proper $k$-coloring
profiles of `G`. -/
theorem feasibleProfilesOf_repGraph {m k : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : Fin k → ℕ) :
    p ∈ feasibleProfilesOf (repGraph m G) k ↔
      ∃ ps : Fin m → Fin k → ℕ, (∀ i : Fin m, ps i ∈ feasibleProfilesOf G k) ∧ ∑ i, ps i = p := by
  simp only [mem_feasibleProfilesOf_iff]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨fun i ↦ profile (fun v ↦ y (i, v)), fun i ↦ ?_, (profile_repGraph y).symm⟩
    refine ⟨Coloring.mk (fun v ↦ y (i, v)) fun {u v} huv ↦ y.valid ⟨rfl, huv⟩, rfl⟩
  · rintro ⟨ps, hps, rfl⟩
    choose ys hys using hps
    refine ⟨Coloring.mk (fun x ↦ ys x.1 x.2) fun {x y} hxy ↦ ?_, ?_⟩
    · rcases hxy with ⟨hi, hadj⟩
      rcases x with ⟨i, u⟩
      rcases y with ⟨j, v⟩
      dsimp at hi hadj
      subst hi
      exact (ys i).valid hadj
    · rw [profile_repGraph]
      exact Finset.sum_congr rfl fun i _ ↦ hys i

/-- Minimum distance to a proper $k$-coloring on `repGraph m G` splits as the sum over the $m$
copies when `G` is $k$-colorable. -/
theorem minProperDist_repGraph {m k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hc : G.Colorable k) (w : Fin m × V → Fin k) :
    minProperDist (repGraph m G) k w = ∑ i : Fin m, minProperDist G k (fun v ↦ w (i, v)) := by
  have hdist_split : ∀ y : Fin m × V → Fin k,
      hammingDist w y = ∑ i : Fin m, hammingDist (fun v ↦ w (i, v)) (fun v ↦ y (i, v)) := by
    intro y
    simp only [hammingDist, Finset.card_filter]
    rw [Fintype.sum_prod_type]
  apply le_antisymm
  · choose ys hys using fun i : Fin m ↦
      exists_coloring_hammingDist_eq_minProperDist hc (fun v ↦ w (i, v))
    let y : (repGraph m G).Coloring (Fin k) :=
      Coloring.mk (fun x ↦ ys x.1 x.2) fun {x y} hxy ↦ by
        rcases hxy with ⟨hi, hadj⟩
        rcases x with ⟨i, u⟩
        rcases y with ⟨j, v⟩
        dsimp at hi hadj
        subst hi
        exact (ys i).valid hadj
    calc minProperDist (repGraph m G) k w
        ≤ hammingDist w y := minProperDist_le w y
      _ = ∑ i : Fin m, hammingDist (fun v ↦ w (i, v)) (ys i) := hdist_split y
      _ = ∑ i : Fin m, minProperDist G k (fun v ↦ w (i, v)) :=
          Finset.sum_congr rfl fun i _ ↦ hys i
  · obtain ⟨y, hy⟩ := exists_coloring_hammingDist_eq_minProperDist (repGraph_colorable hc) w
    rw [← hy, hdist_split y]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let yi : G.Coloring (Fin k) :=
      Coloring.mk (fun v ↦ y (i, v)) fun {u v} huv ↦ y.valid ⟨rfl, huv⟩
    exact minProperDist_le (fun v ↦ w (i, v)) yi

/-- Every profile on `repGraph m G` has palette radius at most `m * fixingNumber G k`. -/
lemma paletteRadius_repGraph_le {m k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hc : G.Colorable k) (a : Fin k → ℕ) :
    paletteRadius (repGraph m G) k a ≤ m * fixingNumber G k := by
  refine Finset.sup_le fun w _ ↦ ?_
  rw [minProperDist_repGraph hc w]
  calc ∑ i : Fin m, minProperDist G k (fun v ↦ w (i, v))
      ≤ ∑ _ : Fin m, fixingNumber G k :=
        Finset.sum_le_sum fun i _ ↦ minProperDist_le_fixingNumber G k _
    _ = m * fixingNumber G k := by simp

/-- Summing $m$ profiles in `allProfiles G k` produces a profile on `repGraph m G` whose palette
radius is at least the sum of the $m$ palette radii. -/
lemma paletteRadius_repGraph_ge_sum {m k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hc : G.Colorable k) (as : Fin m → Fin k → ℕ) (has : ∀ i : Fin m, as i ∈ allProfiles G k) :
    ∑ i : Fin m, paletteRadius G k (as i) ≤ paletteRadius (repGraph m G) k (∑ i, as i) := by
  have hex : ∀ i : Fin m, ∃ w ∈ wordClass G k (as i),
      paletteRadius G k (as i) = minProperDist G k w := by
    intro i
    obtain ⟨w₀, hw₀⟩ := wordClass_nonempty_of_mem_allProfiles (has i)
    obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_sup' ⟨w₀, hw₀⟩ (minProperDist G k)
    exact ⟨w, hw, (Finset.sup'_eq_sup ⟨w₀, hw₀⟩ (minProperDist G k)).symm.trans heq⟩
  choose ws hws hrad using hex
  let w : Fin m × V → Fin k := fun x ↦ ws x.1 x.2
  have hw_mem : w ∈ wordClass (repGraph m G) k (∑ i, as i) := by
    rw [mem_wordClass_iff, profile_repGraph]
    exact Finset.sum_congr rfl fun i _ ↦ (mem_wordClass_iff G k (as i) (ws i)).mp (hws i)
  calc ∑ i : Fin m, paletteRadius G k (as i)
      = ∑ i : Fin m, minProperDist G k (ws i) := Finset.sum_congr rfl fun i _ ↦ hrad i
    _ = minProperDist (repGraph m G) k w := (minProperDist_repGraph hc w).symm
    _ ≤ paletteRadius (repGraph m G) k (∑ i, as i) := Finset.le_sup hw_mem

/-- Cyclic shift by `+ 1` on `Fin k` (for `NeZero k`). -/
def cycShift (k : ℕ) [NeZero k] : Equiv.Perm (Fin k) := Equiv.addRight (1 : Fin k)

/-- The cyclic relabeling $(w, \pi \circ w, \ldots, \pi^{k-1} \circ w)$ of a word `w : V → Fin k`
across `k` copies of `V`. -/
def cycWord (k : ℕ) [NeZero k] {V : Type*} (w : V → Fin k) : Fin k × V → Fin k :=
  fun x ↦ (cycShift k ^ (x.1 : ℕ)) (w x.2)

private lemma cycShift_pow_val (k : ℕ) [NeZero k] (n : ℕ) (c : Fin k) :
    ((cycShift k ^ n) c).1 = (c.1 + n) % k := by
  induction n with
  | zero =>
    simp [cycShift, Nat.mod_eq_of_lt c.2]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((cycShift k ^ n) c + (1 : Fin k) : Fin k)).1 = (c.1 + (n + 1)) % k
    rw [Fin.val_add, ih, Fin.val_one', ← Nat.add_mod, add_assoc]

private lemma cycShift_orbit_bijective (k : ℕ) [NeZero k] (c₀ : Fin k) :
    Function.Bijective (fun j : Fin k ↦ (cycShift k ^ (j : ℕ)) c₀) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij ↦ ?_, rfl⟩
  dsimp only at hij
  have h1 : ((cycShift k ^ i.1) c₀).1 = (c₀.1 + i.1) % k := cycShift_pow_val k i.1 c₀
  have h2 : ((cycShift k ^ j.1) c₀).1 = (c₀.1 + j.1) % k := cycShift_pow_val k j.1 c₀
  have h3 : ((cycShift k ^ i.1) c₀).1 = ((cycShift k ^ j.1) c₀).1 := congrArg Fin.val hij
  have hval : (c₀.1 + i.1) % k = (c₀.1 + j.1) % k := by rw [← h1, ← h2, h3]
  have hc₀ := c₀.2
  have hi := i.2
  have hj := j.2
  have hmod_i : (c₀.1 + i.1) % k = c₀.1 + i.1 ∨
      (k ≤ c₀.1 + i.1 ∧ (c₀.1 + i.1) % k = c₀.1 + i.1 - k) := by
    by_cases hlt : c₀.1 + i.1 < k
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · exact Or.inr ⟨by omega, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]⟩
  have hmod_j : (c₀.1 + j.1) % k = c₀.1 + j.1 ∨
      (k ≤ c₀.1 + j.1 ∧ (c₀.1 + j.1) % k = c₀.1 + j.1 - k) := by
    by_cases hlt : c₀.1 + j.1 < k
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · exact Or.inr ⟨by omega, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]⟩
  rcases hmod_i with hi_eq | ⟨hi_le, hi_eq⟩ <;> rcases hmod_j with hj_eq | ⟨hj_le, hj_eq⟩ <;>
    rw [hi_eq, hj_eq] at hval <;> ext <;> omega

private noncomputable def cycOrbitEquiv (k : ℕ) [NeZero k] (c₀ : Fin k) : Fin k ≃ Fin k :=
  Equiv.ofBijective _ (cycShift_orbit_bijective k c₀)

/-- The cyclic relabeling `cycWord k w` has balanced profile `(n, ..., n)` where `n = |V|`. -/
lemma profile_cycWord (k : ℕ) [NeZero k] {V : Type*} [Fintype V] (w : V → Fin k) :
    profile (cycWord k w) = fun _ : Fin k ↦ Fintype.card V := by
  ext c
  rw [profile_def]
  symm
  refine Finset.card_bij (fun v _ ↦ ((cycOrbitEquiv k (w v)).symm c, v)) ?_ ?_ ?_
  · intro v _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact (cycOrbitEquiv k (w v)).apply_symm_apply c
  · intro v₁ _ v₂ _ h
    exact (Prod.mk.inj h).2
  · rintro ⟨j, v⟩ hmem
    have hval : cycOrbitEquiv k (w v) j = c := (mem_filter.mp hmem).2
    refine ⟨v, mem_univ v, Prod.ext ?_ rfl⟩
    exact (cycOrbitEquiv k (w v)).symm_apply_eq.mpr hval.symm

/-- When `G` is $k$-colorable ($k \ge 1$), the balanced profile `(n, ..., n)` is feasible on
`repGraph k G`. -/
lemma feasible_const_card_repGraph {k : ℕ} [NeZero k] {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hc : G.Colorable k) :
    (fun _ : Fin k ↦ Fintype.card V) ∈ feasibleProfilesOf (repGraph k G) k := by
  obtain ⟨y⟩ := hc
  let yk : (repGraph k G).Coloring (Fin k) :=
    Coloring.mk (cycWord k y) fun {x₁ x₂} hxy ↦ by
      rcases hxy with ⟨hi, hadj⟩
      rcases x₁ with ⟨i, u⟩
      rcases x₂ with ⟨j, v⟩
      dsimp at hi hadj
      subst hi
      exact (cycShift k ^ (i : ℕ)).injective.ne (y.valid hadj)
  exact (mem_feasibleProfilesOf_iff (repGraph k G) k _).mpr ⟨yk, profile_cycWord k y⟩

/-- On $k$ copies of a $k$-colorable graph $G$ ($k \ge 1$), $\beta_k(kG) = k F_k(G)$. -/
theorem paletteWeakVillainy_repGraph_self {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hc : G.Colorable k) :
    paletteWeakVillainy (repGraph k G) k = k * fixingNumber G k := by
  have : NeZero k := ⟨by omega⟩
  apply le_antisymm
  · refine Finset.sup_le fun p _ ↦ paletteRadius_repGraph_le hc p
  · have ha₀ : (profile fun _ : V ↦ (⟨0, hk⟩ : Fin k)) ∈ allProfiles G k :=
      (mem_allProfiles_iff_exists G k _).mpr ⟨_, rfl⟩
    obtain ⟨a, ha, ha_max⟩ := Finset.exists_mem_eq_sup' ⟨_, ha₀⟩ (paletteRadius G k)
    obtain ⟨w₀, hw₀⟩ := wordClass_nonempty_of_mem_allProfiles ha
    obtain ⟨w, hw, hw_max⟩ := Finset.exists_mem_eq_sup' ⟨w₀, hw₀⟩ (minProperDist G k)
    have hdist_w : minProperDist G k w = fixingNumber G k := by
      have h1 : paletteRadius G k a = minProperDist G k w :=
        (Finset.sup'_eq_sup ⟨w₀, hw₀⟩ (minProperDist G k)).symm.trans hw_max
      have h2 : fixingNumber G k = paletteRadius G k a :=
        (Finset.sup'_eq_sup ⟨_, ha₀⟩ (paletteRadius G k)).symm.trans ha_max
      exact h1.symm.trans h2.symm
    have hcyc_mem : cycWord k w ∈
        wordClass (repGraph k G) k (fun _ : Fin k ↦ Fintype.card V) := by
      rw [mem_wordClass_iff, profile_cycWord]
    have hcyc_dist : minProperDist (repGraph k G) k (cycWord k w) = k * fixingNumber G k := by
      rw [minProperDist_repGraph hc (cycWord k w)]
      have hterm : ∀ j : Fin k,
          minProperDist G k (fun v ↦ cycWord k w (j, v)) = fixingNumber G k := by
        intro j
        change minProperDist G k ((cycShift k ^ (j : ℕ)) ∘ w) = fixingNumber G k
        rw [minProperDist_comp_perm, hdist_w]
      simp [hterm]
    calc k * fixingNumber G k
        = minProperDist (repGraph k G) k (cycWord k w) := hcyc_dist.symm
      _ ≤ paletteRadius (repGraph k G) k (fun _ : Fin k ↦ Fintype.card V) :=
          Finset.le_sup hcyc_mem
      _ ≤ paletteWeakVillainy (repGraph k G) k :=
          paletteRadius_le_paletteWeakVillainy (feasible_const_card_repGraph hc)

/-- Upper bound $\beta_k(mG) \le m F_k(G)$ for any $k$-colorable graph $G$. -/
theorem paletteWeakVillainy_repGraph_le {m k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hc : G.Colorable k) :
    paletteWeakVillainy (repGraph m G) k ≤ m * fixingNumber G k :=
  Finset.sup_le fun p _ ↦ paletteRadius_repGraph_le hc p

/-- **Theorem 4.5**: for $k$-colorable $G$, $k \ge 1$, and
$m = qk + r$ with $r < k$,
$$0 \le m F_k(G) - \beta_k(mG) \le r\bigl(F_k(G) - \beta_k(G)\bigr).$$ -/
theorem paletteWeakVillainy_repGraph_bounds {k q r : ℕ} (hk : 1 ≤ k) (hr : r < k)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hc : G.Colorable k) :
    let m := q * k + r
    0 ≤ (m * fixingNumber G k : ℤ) - (paletteWeakVillainy (repGraph m G) k : ℤ) ∧
      (m * fixingNumber G k : ℤ) - (paletteWeakVillainy (repGraph m G) k : ℤ) ≤
        (r : ℤ) * ((fixingNumber G k : ℤ) - (paletteWeakVillainy G k : ℤ)) := by
  intro m
  have _ := hr
  have hup : paletteWeakVillainy (repGraph m G) k ≤ m * fixingNumber G k :=
    paletteWeakVillainy_repGraph_le hc
  have hqk : q * (k * fixingNumber G k) ≤ paletteWeakVillainy (repGraph (q * k) G) k := by
    rw [Iso.paletteWeakVillainy_eq (repGraph_mul_iso q k G) k,
      ← paletteWeakVillainy_repGraph_self hk hc]
    obtain ⟨p₀, hp₀⟩ := (feasibleProfilesOf_nonempty_iff (repGraph k G) k).mpr
      (repGraph_colorable hc)
    obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup' ⟨p₀, hp₀⟩
      (paletteRadius (repGraph k G) k)
    have hrad : paletteRadius (repGraph k G) k p = paletteWeakVillainy (repGraph k G) k :=
      hpmax.symm.trans (Finset.sup'_eq_sup ⟨p₀, hp₀⟩ (paletteRadius (repGraph k G) k))
    have hp_sum : ∑ _ : Fin q, p ∈ feasibleProfilesOf (repGraph q (repGraph k G)) k :=
      (feasibleProfilesOf_repGraph (m := q) (k := k) (repGraph k G) _).mpr
        ⟨fun _ ↦ p, fun _ ↦ hp, rfl⟩
    calc q * paletteWeakVillainy (repGraph k G) k
        = ∑ _ : Fin q, paletteRadius (repGraph k G) k p := by simp [hrad]
      _ ≤ paletteRadius (repGraph q (repGraph k G)) k (∑ _ : Fin q, p) :=
          paletteRadius_repGraph_ge_sum (repGraph_colorable hc) (fun _ ↦ p)
            (fun _ ↦ feasibleProfilesOf_subset_allProfiles _ k hp)
      _ ≤ paletteWeakVillainy (repGraph q (repGraph k G)) k :=
          paletteRadius_le_paletteWeakVillainy hp_sum
  have hr_bound : r * paletteWeakVillainy G k ≤ paletteWeakVillainy (repGraph r G) k := by
    obtain ⟨p₀, hp₀⟩ := (feasibleProfilesOf_nonempty_iff G k).mpr hc
    obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup' ⟨p₀, hp₀⟩ (paletteRadius G k)
    have hrad : paletteRadius G k p = paletteWeakVillainy G k :=
      hpmax.symm.trans (Finset.sup'_eq_sup ⟨p₀, hp₀⟩ (paletteRadius G k))
    have hp_sum : ∑ _ : Fin r, p ∈ feasibleProfilesOf (repGraph r G) k :=
      (feasibleProfilesOf_repGraph (m := r) (k := k) G _).mpr ⟨fun _ ↦ p, fun _ ↦ hp, rfl⟩
    calc r * paletteWeakVillainy G k
        = ∑ _ : Fin r, paletteRadius G k p := by simp [hrad]
      _ ≤ paletteRadius (repGraph r G) k (∑ _ : Fin r, p) :=
          paletteRadius_repGraph_ge_sum hc (fun _ ↦ p)
            (fun _ ↦ feasibleProfilesOf_subset_allProfiles G k hp)
      _ ≤ paletteWeakVillainy (repGraph r G) k :=
          paletteRadius_le_paletteWeakVillainy hp_sum
  have hlo : q * (k * fixingNumber G k) + r * paletteWeakVillainy G k ≤
      paletteWeakVillainy (repGraph m G) k := by
    rw [Iso.paletteWeakVillainy_eq (repGraph_add_iso (q * k) r G) k,
      paletteWeakVillainy_sum_eq_nat (repGraph_colorable hc) (repGraph_colorable hc)]
    omega
  have hm_expand : m * fixingNumber G k = q * (k * fixingNumber G k) + r * fixingNumber G k := by
    change (q * k + r) * fixingNumber G k = q * (k * fixingNumber G k) + r * fixingNumber G k
    ring
  have hr_expand : (r : ℤ) * ((fixingNumber G k : ℤ) - (paletteWeakVillainy G k : ℤ)) =
      (r * fixingNumber G k : ℤ) - (r * paletteWeakVillainy G k : ℤ) := by
    ring
  constructor <;> omega

/-- Exact equality in **Theorem 4.5**:
$\beta_k(mG) = m F_k(G)$ whenever $k \mid m$. -/
theorem paletteWeakVillainy_repGraph_eq_of_dvd {m k : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ m)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hc : G.Colorable k) :
    paletteWeakVillainy (repGraph m G) k = m * fixingNumber G k := by
  obtain ⟨q, rfl⟩ := hdvd
  obtain ⟨h0, h1⟩ := paletteWeakVillainy_repGraph_bounds (q := q) (r := 0) hk (by omega) hc
  rw [Nat.add_zero] at h0 h1
  rw [mul_comm k q]
  omega

/-- Asymptotic limit in **Theorem 4.5**:
$\lim_{m \to \infty} \beta_k(mG)/m = F_k(G)$. -/
theorem tendsto_paletteWeakVillainy_repGraph_div {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hc : G.Colorable k) :
    Filter.Tendsto (fun m : ℕ ↦ (paletteWeakVillainy (repGraph m G) k : ℝ) / (m : ℝ))
      Filter.atTop (nhds (fixingNumber G k : ℝ)) := by
  let C : ℝ := (k : ℝ) * (fixingNumber G k : ℝ)
  have hlow_tendsto : Filter.Tendsto (fun m : ℕ ↦ (fixingNumber G k : ℝ) - C / (m : ℝ))
      Filter.atTop (nhds (fixingNumber G k : ℝ)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hdiv_mod : m = (m / k) * k + (m % k) := by
      have := Nat.div_add_mod m k
      linarith
    have hr_lt : m % k < k := Nat.mod_lt m (by omega)
    obtain ⟨_, h1⟩ := paletteWeakVillainy_repGraph_bounds (q := m / k) (r := m % k) hk hr_lt hc
    rw [← hdiv_mod] at h1
    have hβF : paletteWeakVillainy G k ≤ fixingNumber G k :=
      paletteWeakVillainy_le_fixingNumber G k
    have hdiff_le : (m : ℝ) * (fixingNumber G k : ℝ) -
        (paletteWeakVillainy (repGraph m G) k : ℝ) ≤ C := by
      have h1_real : ((m * fixingNumber G k : ℤ) -
          (paletteWeakVillainy (repGraph m G) k : ℤ) : ℝ) ≤
          (((m % k : ℕ) : ℤ) * ((fixingNumber G k : ℤ) - (paletteWeakVillainy G k : ℤ)) : ℝ) := by
        exact_mod_cast h1
      push_cast at h1_real
      have hr_le : ((m % k : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hr_lt.le
      have hnonneg : (0 : ℝ) ≤ (fixingNumber G k : ℝ) - (paletteWeakVillainy G k : ℝ) := by
        have : (paletteWeakVillainy G k : ℝ) ≤ (fixingNumber G k : ℝ) := Nat.cast_le.mpr hβF
        linarith
      have hsub_le : (fixingNumber G k : ℝ) - (paletteWeakVillainy G k : ℝ) ≤
          (fixingNumber G k : ℝ) := by
        have : (0 : ℝ) ≤ (paletteWeakVillainy G k : ℝ) := Nat.cast_nonneg _
        linarith
      calc (m : ℝ) * (fixingNumber G k : ℝ) - (paletteWeakVillainy (repGraph m G) k : ℝ)
          ≤ ((m % k : ℕ) : ℝ) * ((fixingNumber G k : ℝ) - (paletteWeakVillainy G k : ℝ)) := h1_real
        _ ≤ (k : ℝ) * (fixingNumber G k : ℝ) :=
            mul_le_mul hr_le hsub_le hnonneg (Nat.cast_nonneg k)
    rw [le_div_iff₀ hm_pos]
    calc ((fixingNumber G k : ℝ) - C / (m : ℝ)) * (m : ℝ)
        = (m : ℝ) * (fixingNumber G k : ℝ) - C := by
          rw [sub_mul, div_mul_cancel₀ _ hm_pos.ne', mul_comm]
      _ ≤ (paletteWeakVillainy (repGraph m G) k : ℝ) := by linarith
  · refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [div_le_iff₀ hm_pos, mul_comm]
    exact_mod_cast paletteWeakVillainy_repGraph_le (m := m) hc

/-- **Corollary 4.7**: for a graph $G$ with
$\chi(G) = k \ge 1$, the following are equivalent:
1. $B_{\mathrm w}(G) = F_k(G)$;
2. $B_{\mathrm w}(mG) = m B_{\mathrm w}(G)$ for every integer $m \ge 1$;
3. $B_{\mathrm w}(kG) = k B_{\mathrm w}(G)$. -/
theorem all_repetition_weakVillainy_tfae {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.chromaticNumber = k) :
    List.TFAE
      [ weakVillainy G = fixingNumber G k,
        ∀ m : ℕ, 1 ≤ m → weakVillainy (repGraph m G) = m * weakVillainy G,
        weakVillainy (repGraph k G) = k * weakVillainy G ] := by
  have : Nonempty V := nonempty_of_chromaticNumber_eq hG hk
  have hc : G.Colorable k := colorable_of_chromaticNumber_eq hG
  have hGw : weakVillainy G = paletteWeakVillainy G k := by
    rw [← paletteWeakVillainy_chromaticNumber G, hG, ENat.toNat_natCast]
  have hrep_w : ∀ m : ℕ, 1 ≤ m →
      weakVillainy (repGraph m G) = paletteWeakVillainy (repGraph m G) k := by
    intro m hm
    have : Nonempty (Fin m × V) := ⟨⟨⟨0, hm⟩, Classical.arbitrary V⟩⟩
    rw [← paletteWeakVillainy_chromaticNumber (repGraph m G),
      chromaticNumber_repGraph hm G, hG, ENat.toNat_natCast]
  tfae_have 1 → 2 := by
    intro h1 m hm
    rw [hrep_w m hm, h1]
    have hdiv_mod : m = (m / k) * k + (m % k) := by
      have := Nat.div_add_mod m k
      linarith
    have hr_lt : m % k < k := Nat.mod_lt m (by omega)
    obtain ⟨h0, hup⟩ := paletteWeakVillainy_repGraph_bounds (q := m / k) (r := m % k) hk hr_lt hc
    rw [← hdiv_mod] at h0 hup
    rw [← hGw, h1] at hup
    omega
  tfae_have 2 → 3 := fun h2 ↦ h2 k hk
  tfae_have 3 → 1 := by
    intro h3
    rw [hrep_w k hk, paletteWeakVillainy_repGraph_eq_of_dvd hk (dvd_refl k) hc] at h3
    exact (Nat.eq_of_mul_eq_mul_left hk h3).symm
  tfae_finish

end RepeatedCopies

end Papers.arxiv_2610_13556
