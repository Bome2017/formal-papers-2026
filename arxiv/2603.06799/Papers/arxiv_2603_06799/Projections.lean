module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Daniel Dobak, Vojtěch Rödl,
   Marcelo Sales, "On Ramsey numbers of Steiner systems", arXiv:2603.06799,
   https://arxiv.org/abs/2603.06799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06799.SeparatedSets
import Mathlib.Tactic

/-!
# Left-Comb Projections, Right-Comb Projections, and the $k = 3$ Stepping-Up Base Case

This module formalizes Propositions 2.6, 2.7, and 2.8 (`\label{prop: leftcomb}`,
`\label{prop: rightprojection}`, and `\label{prop: basecase}`, lines 753–1505) of Ayush Basu,
Daniel Dobak, Vojtěch Rödl, and Marcelo Sales, *"On Ramsey numbers of Steiner systems"*
(`arXiv:2603.06799`):

- **Proposition 2.6** (`prop_leftComb_chi3`, `prop_leftComb_chi4`): if
  $Y = \{y_0 < \cdots < y_\ell\}$ forms a left comb and all edges
  $Y^J = \{y_J\} \cup \{y_j : j \in J\}$ for $J \in \{2, \ldots, \ell\}^{(k-1)}$
  ($y_0 \le y_J \le y_1$) receive color $\alpha$ under $\chi_c$, then $\pi(Y \setminus \{y_0\})$
  has size $\ell - 1$ and its $(k - 1)$-subsets are monochromatic under $c$ (in color matching
  $\alpha$ when $k = 3$, and color $3 - \alpha$ when $k \ge 4$).
- **Proposition 2.7** (`prop_rightProjection_with_proj`, `prop_rightProjection`): if
  $Y = \{y_0 < \cdots < y_\ell\}$ forms a right comb ($k \ge 4$, $1 \in I \in [\ell]^{(k-1)}$),
  $y_0 \le y_I < y_1$ satisfies $a(y_I, y_1) = a(y_0, y_1)$, and all edges $Y^J$ for
  $J \in \Omega_I$ receive color $\alpha$ under $\chi_c$, then $c^{-1}(\alpha)$ contains a
  monochromatic ordered copy of some
  $(F, <) \in \mathcal{F}_{I \setminus \{\max I\}}^{(k-1)}(\ell - 1)$ with distinguished vertex set
  $\pi(Y)$.
- **Proposition 2.8** (`baseCase_isLeftComb`, `prop_baseCase`): if $c : [N]^{(2)} \to \{0, 1\}$ has
  no monochromatic $K_t^{(2)}$ ($N \ge n > t \ge 1$), then $\chi_c : [2^N]^{(3)} \to \mathbb{Z}_4$
  contains no monochromatic copy of any member of $\mathcal{F}_{\{1,2\}}^{(3)}(n)$ in colors
  $\{0, 1\}$ and no monochromatic copy of any member of
  $\mathrm{rev}\,\mathcal{F}_{\{1,2\}}^{(3)}(n)$ in colors $\{2, 3\}$.

## Main declarations

- `Papers.«arxiv-2603.06799».card_projFinSet_erase_zero_of_isLeftComb`:
  `#(projFinSet (Y.erase (y 0))) = ℓ - 1` for any left comb $Y = \{y_0 < \cdots < y_\ell\}$.
- `Papers.«arxiv-2603.06799».leftComb_auxEdge_and_proj`: every auxiliary edge $Y^J$ over a left comb
  is a left comb projecting onto $\{\delta_j : j \in J\}$.
- `Papers.«arxiv-2603.06799».prop_leftComb_chi3`: Proposition 2.6 for $k = 3$.
- `Papers.«arxiv-2603.06799».prop_leftComb_chi4`: Proposition 2.6 for $k \ge 4$.
- `Papers.«arxiv-2603.06799».prop_rightProjection_with_proj`, `prop_rightProjection`:
  Proposition 2.7 (with distinguished vertex set $\pi(Y)$, and `ContainsMonoOrdCopy` form).
- `Papers.«arxiv-2603.06799».baseCase_isLeftComb`: inner left-comb claim of Proposition 2.8.
- `Papers.«arxiv-2603.06799».prop_baseCase`: Proposition 2.8 ($k = 3$ stepping-up base case).

## Source correspondence

- `ramsey_steiner.tex`, lines 754–835 (`\label{prop: leftcomb}`):
  `card_projFinSet_erase_zero_of_isLeftComb`, `leftComb_auxEdge_and_proj`, `prop_leftComb_chi3`,
  `prop_leftComb_chi4`.
- `ramsey_steiner.tex`, lines 836–1345 (`\label{prop: rightprojection}`):
  `prop_rightProjection_with_proj`, `prop_rightProjection`.
- `ramsey_steiner.tex`, lines 1349–1505 (`\label{prop: basecase}`):
  `baseCase_isLeftComb`, `prop_baseCase`.
-/

public section

namespace Papers.arxiv_2603_06799

open Finset

universe u

/-! ### 1. Left Comb Projection -/

/-- The 1-indexed consecutive common-ancestor level
$\delta_j := \delta(y_{j-1}, y_j) \in \mathrm{Fin}\,N$ ($1 \le j \le \ell$) of a strictly
increasing leaf sequence $y_0 < y_1 < \cdots < y_\ell$. -/
def leftSeqDelta {N ℓ : ℕ} (hℓ : 2 ≤ ℓ) {y : ℕ → Fin (2 ^ N)}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) (j : ℕ) : Fin N :=
  if hj : 1 ≤ j ∧ j ≤ ℓ then
    stepDeltaFin (natSeqOrderEmb ℓ hy).strictMono ⟨j - 1, by omega⟩
  else
    stepDeltaFin (natSeqOrderEmb ℓ hy).strictMono ⟨0, by omega⟩

private lemma leftSeqDelta_eq {N ℓ : ℕ} (hℓ : 2 ≤ ℓ) {y : ℕ → Fin (2 ^ N)}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) {j : ℕ} (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ) :
    leftSeqDelta hℓ hy j =
      stepDeltaFin (natSeqOrderEmb ℓ hy).strictMono ⟨j - 1, by omega⟩ := by
  simp only [leftSeqDelta, hj1, hjℓ, and_self, ↓reduceDIte]

private lemma val_leftSeqDelta_add_one {N ℓ : ℕ} (hℓ : 2 ≤ ℓ) {y : ℕ → Fin (2 ^ N)}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) {j : ℕ} (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ) :
    (leftSeqDelta hℓ hy j).val + 1 = delta (y (j - 1)) (y j) := by
  rw [leftSeqDelta_eq hℓ hy hj1 hjℓ]
  have hv := val_stepDeltaFin_add_one (natSeqOrderEmb ℓ hy).strictMono ⟨j - 1, by omega⟩
  simp only [natSeqOrderEmb_apply] at hv
  rwa [show j - 1 + 1 = j by omega] at hv

private lemma strictAntiOn_leftSeqDelta {N ℓ : ℕ} (hℓ : 2 ≤ ℓ) {y : ℕ → Fin (2 ^ N)}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j)
    (hY : IsLeftComb ((Finset.Iic ℓ).image y)) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjℓ : j ≤ ℓ) :
    leftSeqDelta hℓ hy j < leftSeqDelta hℓ hy i := by
  have hY' : IsLeftComb (Finset.univ.image (natSeqOrderEmb ℓ hy)) :=
    (image_Iic_eq_univ_image_natSeqOrderEmb ℓ hy) ▸ hY
  rw [leftSeqDelta_eq hℓ hy (by omega) hjℓ, leftSeqDelta_eq hℓ hy hi1 (by omega)]
  exact IsLeftComb.stepDeltaFin_strictAnti (natSeqOrderEmb ℓ hy).strictMono hY'
    (Fin.lt_def.mpr (by dsimp; omega))

private lemma projFinSet_erase_zero_eq_image {N ℓ : ℕ} (hℓ : 2 ≤ ℓ) {y : ℕ → Fin (2 ^ N)}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j) :
    projFinSet (((Finset.Iic ℓ).image y).erase (y 0)) =
      (Finset.Icc 2 ℓ).image (leftSeqDelta hℓ hy) := by
  rw [erase_zero_image_Iic hy]
  let f : Fin ℓ → Fin (2 ^ N) := fun m ↦ y (m.1 + 1)
  have hf : StrictMono f := fun a b hab ↦
    hy (by have := Fin.lt_def.mp hab; omega) (by have := b.2; omega)
  have himg : (Finset.Icc 1 ℓ).image y = Finset.univ.image f := by
    ext z; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_univ, true_and, f]
    exact ⟨fun ⟨i, ⟨hi1, hiℓ⟩, hEq⟩ ↦ ⟨⟨i - 1, by omega⟩, by rwa [show i - 1 + 1 = i by omega]⟩,
      fun ⟨m, hEq⟩ ↦ ⟨m.1 + 1, ⟨by omega, by have := m.2; omega⟩, hEq⟩⟩
  rw [himg, projFinSet_image_eq_stepDeltaFin hf]
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨m.1 + 2, ⟨by omega, by have := m.2; omega⟩, ?_⟩
    apply Fin.ext; apply Nat.add_right_cancel (m := 1)
    rw [val_leftSeqDelta_add_one hℓ hy (by omega) (by have := m.2; omega),
      val_stepDeltaFin_add_one hf m]
    dsimp only [f]; rw [show m.1 + 2 - 1 = m.1 + 1 by omega]
  · rintro ⟨j, ⟨hj2, hjℓ⟩, rfl⟩
    refine ⟨⟨j - 2, by omega⟩, ?_⟩
    apply Fin.ext; apply Nat.add_right_cancel (m := 1)
    rw [val_stepDeltaFin_add_one hf ⟨j - 2, by omega⟩,
      val_leftSeqDelta_add_one hℓ hy (by omega) hjℓ]
    dsimp only [f]
    rw [show j - 2 + 1 = j - 1 by omega, show j - 1 + 1 = j by omega]

/-- For any left comb $Y = \{y_0 < y_1 < \cdots < y_\ell\}$ ($\ell \ge 2$), the erased leaf set has
cardinality $\ell$ and its projection $\pi(Y \setminus \{y_0\})$ has cardinality $\ell - 1$. -/
theorem card_projFinSet_erase_zero_of_isLeftComb {N ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {y : ℕ → Fin (2 ^ N)} (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j)
    (hY : IsLeftComb ((Finset.Iic ℓ).image y)) :
    #(((Finset.Iic ℓ).image y).erase (y 0)) = ℓ ∧
      #(projFinSet (((Finset.Iic ℓ).image y).erase (y 0))) = ℓ - 1 := by
  have hmem0 : y 0 ∈ (Finset.Iic ℓ).image y :=
    Finset.mem_image_of_mem y (Finset.mem_Iic.mpr (by omega))
  have hcardE : #(((Finset.Iic ℓ).image y).erase (y 0)) = ℓ := by
    rw [Finset.card_erase_of_mem hmem0, card_image_Iic_of_strictMono_le ℓ hy]; omega
  refine ⟨hcardE, ?_⟩
  rw [projFinSet_erase_zero_eq_image hℓ hy, Finset.card_image_of_injOn]
  · rw [Nat.card_Icc]; omega
  · intro a ha b hb hEq
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hEq (strictAntiOn_leftSeqDelta hℓ hy hY (by omega) hlt hb.2).ne'
    · rfl
    · exact absurd hEq (strictAntiOn_leftSeqDelta hℓ hy hY (by omega) hgt ha.2).ne

/-- For any left comb $Y = \{y_0 < y_1 < \cdots < y_\ell\}$ ($3 \le k \le \ell$), every
$J \in \{2, \ldots, \ell\}^{(k-1)}$, and $y_0 \le y_J \le y_1$, the edge
$Y^J = \{y_J\} \cup \{y_j : j \in J\}$ forms a left comb with projection
$\pi(Y^J) = \{\delta_j : j \in J\}$. -/
theorem leftComb_auxEdge_and_proj {N k ℓ : ℕ} (hk : 3 ≤ k) (hkℓ : k ≤ ℓ)
    {y : ℕ → Fin (2 ^ N)} (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j)
    (hY : IsLeftComb ((Finset.Iic ℓ).image y))
    {J : Finset ℕ} (hJ : J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1))
    {yJ : Fin (2 ^ N)} (hyJ0 : y 0 ≤ yJ) (hyJ1 : yJ ≤ y 1) :
    IsLeftComb (insert yJ (J.image y)) ∧
      projFinSet (insert yJ (J.image y)) =
        J.image (leftSeqDelta (by omega : 2 ≤ ℓ) hy) := by
  have hℓ2 : 2 ≤ ℓ := by omega
  obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hJ
  have hY' : IsLeftComb (Finset.univ.image (natSeqOrderEmb ℓ hy)) :=
    (image_Iic_eq_univ_image_natSeqOrderEmb ℓ hy) ▸ hY
  have hY_pred : ∀ ⦃a b : ℕ⦄, a < b → b ≤ ℓ → delta (y a) (y b) = delta (y (b - 1)) (y b) := by
    intro a b hab hbℓ
    have h := (IsLeftComb.gca_eq_pred (natSeqOrderEmb ℓ hy).strictMono hY'
      (Fin.lt_def.mpr (by dsimp; omega) : (⟨a, by omega⟩ : Fin (ℓ + 1)) < ⟨b, by omega⟩)).2
    simpa only [natSeqOrderEmb_apply] using h
  let jEmb : Fin (k - 1) ↪o ℕ := J.orderEmbOfFin hJcard
  have hj_bounds : ∀ r : Fin (k - 1), 2 ≤ jEmb r ∧ jEmb r ≤ ℓ := fun r ↦
    Finset.mem_Icc.mp (hJsub (Finset.orderEmbOfFin_mem J hJcard r))
  let g : Fin k → Fin (2 ^ N) := fun r ↦
    if hr : r.1 = 0 then yJ else y (jEmb ⟨r.1 - 1, by have := r.2; omega⟩)
  have hg : StrictMono g := by
    intro a b hab; rw [Fin.lt_def] at hab
    by_cases ha0 : a.1 = 0
    · have hb0 : b.1 ≠ 0 := by omega
      simp only [g, ha0, hb0, ↓reduceDIte]
      have hb_ge2 := (hj_bounds ⟨b.1 - 1, by have := b.2; omega⟩).1
      have hb_leℓ := (hj_bounds ⟨b.1 - 1, by have := b.2; omega⟩).2
      exact lt_of_le_of_lt hyJ1 (hy (by omega) hb_leℓ)
    · have hb0 : b.1 ≠ 0 := by omega
      simp only [g, ha0, hb0, ↓reduceDIte]
      have hltJ : jEmb ⟨a.1 - 1, by have := a.2; omega⟩ <
          jEmb ⟨b.1 - 1, by have := b.2; omega⟩ :=
        jEmb.strictMono (Fin.lt_def.mpr (by dsimp; omega))
      exact hy hltJ (hj_bounds ⟨b.1 - 1, by have := b.2; omega⟩).2
  have hg_img : Finset.univ.image g = insert yJ (J.image y) := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr0 : r.1 = 0
      · exact Or.inl (by simp [g, hr0])
      · exact Or.inr ⟨jEmb ⟨r.1 - 1, by have := r.2; omega⟩,
          Finset.orderEmbOfFin_mem J hJcard _, by simp [g, hr0]⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [g]⟩
      · have huR : u ∈ Set.range jEmb := by rw [Finset.range_orderEmbOfFin]; exact hu
        rcases huR with ⟨s, rfl⟩
        exact ⟨⟨s.1 + 1, by have := s.2; omega⟩, by simp [g]⟩
  have hk1_pos : 0 < k - 1 := by omega
  have hstep : ∀ r : Fin (k - 1),
      stepDeltaFin hg r = leftSeqDelta hℓ2 hy (jEmb r) := by
    intro r
    apply Fin.ext; apply Nat.add_right_cancel (m := 1)
    obtain ⟨hr2, hrℓ⟩ := hj_bounds r
    rw [val_stepDeltaFin_add_one hg r, val_leftSeqDelta_add_one hℓ2 hy (by omega) hrℓ]
    by_cases hr0 : r.1 = 0
    · have hrEq : r = ⟨0, hk1_pos⟩ := Fin.ext hr0
      subst hrEq
      have hg0 : g ⟨0, by omega⟩ = yJ := rfl
      have hg1 : g ⟨0 + 1, by omega⟩ = y (jEmb ⟨0, hk1_pos⟩) := rfl
      dsimp only
      rw [hg0, hg1]
      have h01_le : delta (y 0) (y 1) ≤ delta yJ (y 1) := by
        have hmin := delta_eq_min_of_le hyJ0 hyJ1; omega
      have h1j_eq : delta (y 1) (y (jEmb ⟨0, hk1_pos⟩)) =
          delta (y (jEmb ⟨0, hk1_pos⟩ - 1)) (y (jEmb ⟨0, hk1_pos⟩)) :=
        hY_pred (by omega) hrℓ
      have h1j_lt : delta (y (jEmb ⟨0, hk1_pos⟩ - 1)) (y (jEmb ⟨0, hk1_pos⟩)) <
          delta (y 0) (y 1) := by
        have hltF := strictAntiOn_leftSeqDelta hℓ2 hy hY le_rfl (by omega) hrℓ
        have hv1 := val_leftSeqDelta_add_one hℓ2 hy (by omega) hrℓ
        have hv0 : (leftSeqDelta hℓ2 hy 1).val + 1 = delta (y 0) (y 1) :=
          val_leftSeqDelta_add_one hℓ2 hy le_rfl (by omega)
        have := Fin.lt_def.mp hltF; omega
      have hminJ := delta_eq_min_of_le hyJ1 (hy (by omega) hrℓ).le
      omega
    · have hg_r : g ⟨r.1, by have := r.2; omega⟩ =
          y (jEmb ⟨r.1 - 1, by have := r.2; omega⟩) := by simp [g, hr0]
      have hg_r1 : g ⟨r.1 + 1, by have := r.2; omega⟩ = y (jEmb r) := by simp [g]
      rw [hg_r, hg_r1]
      have hltJ : jEmb ⟨r.1 - 1, by have := r.2; omega⟩ < jEmb r :=
        jEmb.strictMono (Fin.lt_def.mpr (by dsimp; omega))
      exact hY_pred hltJ hrℓ
  have hcomb : IsLeftComb (Finset.univ.image g) := by
    rw [isLeftComb_image_iff_of_strictMono hg]
    refine ⟨hk, fun i hi ↦ ?_⟩
    have hlt_r : jEmb ⟨i, by omega⟩ < jEmb ⟨i + 1, by omega⟩ :=
      jEmb.strictMono (Fin.lt_def.mpr (by dsimp; omega))
    have hltF := strictAntiOn_leftSeqDelta hℓ2 hy hY
      (by have := (hj_bounds ⟨i, by omega⟩).1; omega) hlt_r (hj_bounds ⟨i + 1, by omega⟩).2
    rw [← hstep ⟨i + 1, by omega⟩, ← hstep ⟨i, by omega⟩] at hltF
    have hv1 : (stepDeltaFin hg ⟨i + 1, by omega⟩).val + 1 =
        delta (g ⟨i + 1, by omega⟩) (g ⟨i + 2, hi⟩) :=
      val_stepDeltaFin_add_one hg ⟨i + 1, by omega⟩
    have hv0 : (stepDeltaFin hg ⟨i, by omega⟩).val + 1 =
        delta (g ⟨i, by omega⟩) (g ⟨i + 1, by omega⟩) :=
      val_stepDeltaFin_add_one hg ⟨i, by omega⟩
    have := Fin.lt_def.mp hltF; omega
  rw [← hg_img]
  refine ⟨hcomb, ?_⟩
  rw [projFinSet_image_eq_stepDeltaFin hg]
  ext d; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨jEmb r, Finset.orderEmbOfFin_mem J hJcard r, (hstep r).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have huR : u ∈ Set.range jEmb := by rw [Finset.range_orderEmbOfFin]; exact hu
    rcases huR with ⟨r, rfl⟩
    exact ⟨r, hstep r⟩

private lemma exists_powersetCard_of_subset_projFinSet_erase_zero {N k ℓ : ℕ}
    (hk : 3 ≤ k) (hkℓ : k ≤ ℓ) {y : ℕ → Fin (2 ^ N)}
    (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j)
    (hY : IsLeftComb ((Finset.Iic ℓ).image y))
    {e : Finset (Fin N)} (heSub : e ⊆ projFinSet (((Finset.Iic ℓ).image y).erase (y 0)))
    (heCard : #e = k - 1) :
    ∃ J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1),
      J.image (leftSeqDelta (by omega : 2 ≤ ℓ) hy) = e := by
  have hℓ2 : 2 ≤ ℓ := by omega
  rw [projFinSet_erase_zero_eq_image hℓ2 hy] at heSub
  let δ := leftSeqDelta hℓ2 hy
  have hinj : Set.InjOn δ (Finset.Icc 2 ℓ : Set ℕ) := by
    intro a ha b hb hEq
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hEq (strictAntiOn_leftSeqDelta hℓ2 hy hY (by omega) hlt hb.2).ne'
    · rfl
    · exact absurd hEq (strictAntiOn_leftSeqDelta hℓ2 hy hY (by omega) hgt ha.2).ne
  let J := (Finset.Icc 2 ℓ).filter (fun j ↦ δ j ∈ e)
  have hJsub : J ⊆ Finset.Icc 2 ℓ := Finset.filter_subset _ _
  have hJimg : J.image δ = e := by
    ext v; simp only [Finset.mem_image, Finset.mem_filter, J]
    refine ⟨fun ⟨j, ⟨_, hve⟩, hEq⟩ ↦ hEq ▸ hve, fun hve ↦ ?_⟩
    rcases Finset.mem_image.mp (heSub hve) with ⟨j, hj, rfl⟩
    exact ⟨j, ⟨hj, hve⟩, rfl⟩
  have hJcard : #J = k - 1 := by
    have hsubC : (J : Set ℕ) ⊆ Finset.Icc 2 ℓ := fun x hx ↦ hJsub hx
    rw [← Finset.card_image_of_injOn (hinj.mono hsubC), hJimg, heCard]
  exact ⟨J, Finset.mem_powersetCard.mpr ⟨hJsub, hJcard⟩, hJimg⟩

/-- Left-comb projection for $k = 3$: if $Y = \{y_0 < y_1 < \cdots < y_\ell\}$ ($\ell \ge 3$)
forms a left comb and every edge $Y^J = \{y_J\} \cup \{y_j : j \in J\}$ for
$J \in \{2, \ldots, \ell\}^{(2)}$ ($y_0 \le y_J \le y_1$) has color $\alpha$ under `chi3 c`, then
$\pi(Y \setminus \{y_0\})$ has size $\ell - 1$ and is $2$-uniformly monochromatic under $c$ in the
color $\beta \in \{0, 1\}$ matching $\alpha$. -/
theorem prop_leftComb_chi3 {N ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (c : {e : Finset (Fin N) // #e = 2} → Fin 2) {α : ZMod 4}
    {y : ℕ → Fin (2 ^ N)} (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j)
    (hY : IsLeftComb ((Finset.Iic ℓ).image y))
    {yAux : Finset ℕ → Fin (2 ^ N)}
    (hyAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard 2 →
      y 0 ≤ yAux J ∧ yAux J ≤ y 1)
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard 2 →
      ∀ (he : #(insert (yAux J) (J.image y)) = 3),
        chi3 c ⟨insert (yAux J) (J.image y), he⟩ = α) :
    #(projFinSet (((Finset.Iic ℓ).image y).erase (y 0))) = ℓ - 1 ∧
      ∃ β : Fin 2, ((β : ℕ) : ZMod 4) = α ∧
        Finset.IsUniformMono 2 c β (projFinSet (((Finset.Iic ℓ).image y).erase (y 0))) := by
  have hcardP := (card_projFinSet_erase_zero_of_isLeftComb (by omega) hy hY).2
  have h23_pow : ({2, 3} : Finset ℕ) ∈ (Finset.Icc 2 ℓ).powersetCard 2 := by
    rw [Finset.mem_powersetCard]; refine ⟨?_, by decide⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]; rcases hx with rfl | rfl <;> omega
  have heval : ∀ {J : Finset ℕ} (hJ : J ∈ (Finset.Icc 2 ℓ).powersetCard 2)
      {e : Finset (Fin N)} (heCard : #e = 2)
      (heEq : projFinSet (insert (yAux J) (J.image y)) = e),
      ((c ⟨e, heCard⟩ : ℕ) : ZMod 4) = α := by
    intro J hJ e heCard heEq
    obtain ⟨hyJ0, hyJ1⟩ := hyAux hJ
    have hcardYJ : #(insert (yAux J) (J.image y)) = 3 :=
      (notMem_image_and_card_insert_of_le_one hy hJ hyJ1).2
    obtain ⟨hLYJ, _⟩ := leftComb_auxEdge_and_proj le_rfl hℓ hy hY hJ hyJ0 hyJ1
    have hcJ := hcol hJ hcardYJ
    rw [chi3_of_isLeftComb c _ hLYJ] at hcJ
    exact (congrArg (fun p ↦ ((c p : ℕ) : ZMod 4)) (Subtype.ext heEq.symm)).trans hcJ
  obtain ⟨hL23, _⟩ := leftComb_auxEdge_and_proj le_rfl hℓ hy hY h23_pow
    (hyAux h23_pow).1 (hyAux h23_pow).2
  have hcard23 : #(projFinSet (insert (yAux {2, 3}) (({2, 3} : Finset ℕ).image y))) = 2 := by
    rw [card_projFinSet_of_comb (Or.inl hL23),
      (notMem_image_and_card_insert_of_le_one hy h23_pow (hyAux h23_pow).2).2]
  let β : Fin 2 := c ⟨projFinSet (insert (yAux {2, 3}) (({2, 3} : Finset ℕ).image y)), hcard23⟩
  have hβα : ((β : ℕ) : ZMod 4) = α := heval h23_pow hcard23 rfl
  refine ⟨hcardP, β, hβα, Finset.isUniformMono_iff.mpr fun e heCard heSub ↦ ?_⟩
  obtain ⟨J, hJ, hJimg⟩ :=
    exists_powersetCard_of_subset_projFinSet_erase_zero (k := 3) le_rfl hℓ hy hY heSub heCard
  obtain ⟨_, hprojEq⟩ := leftComb_auxEdge_and_proj le_rfl hℓ hy hY hJ (hyAux hJ).1 (hyAux hJ).2
  have hce : ((c ⟨e, heCard⟩ : ℕ) : ZMod 4) = ((β : ℕ) : ZMod 4) :=
    (heval hJ heCard (hprojEq.trans hJimg)).trans hβα.symm
  have hfin2 : ∀ x z : Fin 2, ((x : ℕ) : ZMod 4) = ((z : ℕ) : ZMod 4) → x = z := by decide
  exact hfin2 _ _ hce

/-- Left-comb projection for $k \ge 4$: if $Y = \{y_0 < y_1 < \cdots < y_\ell\}$
($4 \le k \le \ell$) forms a left comb and every edge $Y^J = \{y_J\} \cup \{y_j : j \in J\}$ for
$J \in \{2, \ldots, \ell\}^{(k-1)}$ ($y_0 \le y_J \le y_1$) has color $\alpha$ under `chi4 hk c`,
then $\pi(Y \setminus \{y_0\})$ has size $\ell - 1$ and is $(k - 1)$-uniformly monochromatic in
color $3 - \alpha$ under $c$. -/
theorem prop_leftComb_chi4 {N k ℓ : ℕ} (hk : 4 ≤ k) (hkℓ : k ≤ ℓ)
    (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4) {α : ZMod 4}
    {y : ℕ → Fin (2 ^ N)} (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j)
    (hY : IsLeftComb ((Finset.Iic ℓ).image y))
    {yAux : Finset ℕ → Fin (2 ^ N)}
    (hyAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) →
      y 0 ≤ yAux J ∧ yAux J ≤ y 1)
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) →
      ∀ (he : #(insert (yAux J) (J.image y)) = k),
        chi4 hk c ⟨insert (yAux J) (J.image y), he⟩ = α) :
    #(projFinSet (((Finset.Iic ℓ).image y).erase (y 0))) = ℓ - 1 ∧
      Finset.IsUniformMono (k - 1) c (3 - α)
        (projFinSet (((Finset.Iic ℓ).image y).erase (y 0))) := by
  refine ⟨(card_projFinSet_erase_zero_of_isLeftComb (by omega) hy hY).2,
    Finset.isUniformMono_iff.mpr fun e heCard heSub ↦ ?_⟩
  obtain ⟨J, hJ, hJimg⟩ :=
    exists_powersetCard_of_subset_projFinSet_erase_zero (by omega) hkℓ hy hY heSub heCard
  obtain ⟨hyJ0, hyJ1⟩ := hyAux hJ
  have hcardYJ : #(insert (yAux J) (J.image y)) = k := by
    have h := (notMem_image_and_card_insert_of_le_one hy hJ hyJ1).2; omega
  obtain ⟨hLYJ, hprojEq⟩ := leftComb_auxEdge_and_proj (by omega) hkℓ hy hY hJ hyJ0 hyJ1
  have hcJ := hcol hJ hcardYJ
  rw [chi4_of_isLeftComb hk c _ hLYJ] at hcJ
  have hsub : 3 - c ⟨e, heCard⟩ = α :=
    (congrArg (fun p ↦ 3 - c p) (Subtype.ext (hprojEq.trans hJimg).symm)).trans hcJ
  rw [← hsub, sub_sub_cancel]

/-! ### 2. Right Comb Projection -/

/-- Right-comb projection with explicit distinguished vertex set $\pi(Y)$: given $4 \le k \le \ell$,
$I \in [\ell]^{(k-1)}$ with $1 \in I$, a right comb $Y = \{y_0 < y_1 < \cdots < y_\ell\}$,
auxiliary leaves $y_0 \le y_J \le y_1$ for $J \in \{2, \ldots, \ell\}^{(k-1)}$, and
$y_0 \le y_I < y_1$ with $a(y_I, y_1) = a(y_0, y_1)$, if every edge
$\{y_J\} \cup \{y_i : i \in J\}$ ($J \in \Omega_I$) has color $\alpha$ under `chi4 hk c`, then
$c^{-1}(\alpha)$ contains a monochromatic ordered copy `f : F.V ↪o Fin N` of a member
$F \in \mathcal{F}_{I \setminus \{\max I\}}^{(k-1)}(\ell - 1)$ whose distinguished vertices map onto
`projFinSet Y`. -/
theorem prop_rightProjection_with_proj {N k ℓ : ℕ} (hk : 4 ≤ k) (hkℓ : k ≤ ℓ)
    {I : Finset ℕ} (hI : I ∈ (Finset.Icc 1 ℓ).powersetCard (k - 1)) (h1I : 1 ∈ I)
    (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4) {α : ZMod 4}
    {y : ℕ → Fin (2 ^ N)} (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j)
    (hY : IsRightComb ((Finset.Iic ℓ).image y))
    {yAux : Finset ℕ → Fin (2 ^ N)}
    (hyAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) →
      y 0 ≤ yAux J ∧ yAux J ≤ y 1)
    (hyI : y 0 ≤ yAux I ∧ yAux I < y 1 ∧ gca (yAux I) (y 1) = gca (y 0) (y 1))
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k ℓ I →
      ∀ (he : #(insert (yAux J) (J.image y)) = k),
        chi4 hk c ⟨insert (yAux J) (J.image y), he⟩ = α)
    (hIne : I.Nonempty := ⟨1, h1I⟩) :
    ∃ (F : OrderedHypergraph.{0} (k - 1)),
      F ∈ FFamily.{0} (k - 1) (ℓ - 1) (I.erase (I.max' hIne)) ∧
      ∃ (f : F.V ↪o Fin N) (x : ℕ → F.V) (xAux : Finset ℕ → F.V),
        IsMonoOrdCopy F c α f ∧
        (∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ - 1 → x i < x j) ∧
        xAux (I.erase (I.max' hIne)) = x 0 ∧
        (∀ ⦃J' : Finset ℕ⦄, J' ∈ (Finset.Icc 2 (ℓ - 1)).powersetCard (k - 2) →
          x 0 ≤ xAux J' ∧ xAux J' ≤ x 1) ∧
        (Finset.Iic (ℓ - 1)).image (fun i ↦ f (x i)) = projFinSet ((Finset.Iic ℓ).image y) := by
  classical
  obtain ⟨hIsub, hIcard⟩ := Finset.mem_powersetCard.mp hI
  set M := I.max' hIne
  set I' := I.erase M
  have hM_mem : M ∈ I := I.max'_mem hIne
  have hM_le : M ≤ ℓ := (Finset.mem_Icc.mp (hIsub hM_mem)).2
  have h2_le_M : 2 ≤ M := by
    by_contra! hlt
    have hsub1 : I ⊆ {1} := by
      intro u hu; rw [Finset.mem_singleton]
      have hu1 := (Finset.mem_Icc.mp (hIsub hu)).1
      have huM := I.le_max' u hu; omega
    have hcard_le := Finset.card_le_card hsub1
    simp only [Finset.card_singleton] at hcard_le; omega
  have h1I' : 1 ∈ I' := Finset.mem_erase.mpr ⟨by omega, h1I⟩
  have hI'card : #I' = k - 2 := by rw [Finset.card_erase_of_mem hM_mem, hIcard]; omega
  have hI'sub : I' ⊆ Finset.Icc 1 (ℓ - 1) := by
    intro u hu; obtain ⟨hne, huI⟩ := Finset.mem_erase.mp hu
    have hu1 := (Finset.mem_Icc.mp (hIsub huI)).1
    have huM := I.le_max' u huI
    exact Finset.mem_Icc.mpr ⟨hu1, by omega⟩
  have hY' : IsRightComb (Finset.univ.image (natSeqOrderEmb ℓ hy)) :=
    (image_Iic_eq_univ_image_natSeqOrderEmb ℓ hy) ▸ hY
  let d : Fin ℓ → Fin N := stepDeltaFin (natSeqOrderEmb ℓ hy).strictMono
  have hd_strict : StrictMono d :=
    IsRightComb.stepDeltaFin_strictMono (natSeqOrderEmb ℓ hy).strictMono hY'
  have hY_succ : ∀ ⦃a b : ℕ⦄, a < b → b ≤ ℓ → delta (y a) (y b) = delta (y a) (y (a + 1)) := by
    intro a b hab hbℓ
    have h := (IsRightComb.gca_eq_succ (natSeqOrderEmb ℓ hy).strictMono hY'
      (Fin.lt_def.mpr (by dsimp; omega) : (⟨a, by omega⟩ : Fin (ℓ + 1)) < ⟨b, by omega⟩)).2
    simpa only [natSeqOrderEmb_apply] using h
  let δ : ℕ → Fin N := fun i ↦ if hi : i < ℓ then d ⟨i, hi⟩ else d ⟨0, by omega⟩
  have hδ_val : ∀ {i : ℕ}, i < ℓ → (δ i).val + 1 = delta (y i) (y (i + 1)) := by
    intro i hi; simp only [δ, hi, ↓reduceDIte]
    have hv := val_stepDeltaFin_add_one (natSeqOrderEmb ℓ hy).strictMono ⟨i, hi⟩
    simpa only [natSeqOrderEmb_apply] using hv
  have hδ_mono : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ - 1 → δ i < δ j := by
    intro i j hij hj
    have hiℓ : i < ℓ := by omega
    have hjℓ : j < ℓ := by omega
    simp only [δ, hiℓ, hjℓ, ↓reduceDIte]
    exact hd_strict (Fin.lt_def.mpr hij)
  have hδ_proj : (Finset.Iic (ℓ - 1)).image δ = projFinSet ((Finset.Iic ℓ).image y) := by
    rw [image_Iic_eq_univ_image_natSeqOrderEmb ℓ hy,
      projFinSet_image_eq_stepDeltaFin (natSeqOrderEmb ℓ hy).strictMono]
    ext v; simp only [Finset.mem_image, Finset.mem_Iic, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hiℓ : i < ℓ := by omega
      exact ⟨⟨i, hiℓ⟩, by simp only [δ, hiℓ, ↓reduceDIte]; rfl⟩
    · rintro ⟨m, rfl⟩
      have hmℓ : m.1 < ℓ := by have := m.2; omega
      exact ⟨m.1, by omega, by simp only [δ, hmℓ, ↓reduceDIte]; rfl⟩
  have hins_pow : ∀ {J' : Finset ℕ}, J' ∈ (Finset.Icc 2 (ℓ - 1)).powersetCard (k - 2) →
      insert ℓ J' ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) := by
    intro J' hJ'
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hJ'
    have hnot : ℓ ∉ J' := fun hℓm ↦ by have := (Finset.mem_Icc.mp (hsub hℓm)).2; omega
    rw [Finset.mem_powersetCard, Finset.card_insert_of_notMem hnot, hcard]
    refine ⟨?_, by omega⟩
    intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · obtain ⟨h2, hle⟩ := Finset.mem_Icc.mp (hsub hu')
      exact Finset.mem_Icc.mpr ⟨h2, by omega⟩
  let δAux : Finset ℕ → Fin N := fun J' ↦
    if hJ' : J' ∈ (Finset.Icc 2 (ℓ - 1)).powersetCard (k - 2) then
      deltaFin (lt_of_le_of_lt (hyAux (hins_pow hJ')).2 (hy (by omega) le_rfl)).ne
    else δ 0
  have hI'_not_pow : I' ∉ (Finset.Icc 2 (ℓ - 1)).powersetCard (k - 2) :=
    notMem_powersetCard_Icc_two_of_one_mem h1I'
  have hδAux_I' : δAux I' = δ 0 := by simp only [δAux, hI'_not_pow, ↓reduceDIte]
  have hδAux_bounds : ∀ ⦃J' : Finset ℕ⦄, J' ∈ (Finset.Icc 2 (ℓ - 1)).powersetCard (k - 2) →
      δ 0 ≤ δAux J' ∧ δAux J' ≤ δ 1 := by
    intro J' hJ'
    obtain ⟨hyJ0, hyJ1⟩ := hyAux (hins_pow hJ')
    have hvAux : (δAux J').val + 1 = delta (yAux (insert ℓ J')) (y ℓ) := by
      simp only [δAux, hJ', ↓reduceDIte]; exact val_deltaFin_add_one _
    have hv0 := hδ_val (i := 0) (by omega)
    have hv1 := hδ_val (i := 1) (by omega)
    dsimp at hv0 hv1
    have hlow : delta (y 0) (y 1) ≤ delta (yAux (insert ℓ J')) (y ℓ) := by
      rw [← hY_succ (by omega : 0 < ℓ) le_rfl]
      exact delta_le_delta_of_interval hyJ0
        (lt_of_le_of_lt hyJ1 (hy (by omega) le_rfl)).le le_rfl
    have hhigh : delta (yAux (insert ℓ J')) (y ℓ) ≤ delta (y 1) (y 2) := by
      rw [← hY_succ (by omega : 1 < ℓ) le_rfl]
      exact delta_le_delta_of_interval hyJ1 (hy (by omega) le_rfl).le le_rfl
    exact ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
  let liftSet : Finset ℕ → Finset ℕ := fun J' ↦ if J' = I' then I else insert ℓ J'
  have hlift_mem : ∀ {J' : Finset ℕ}, J' ∈ omegaSet (k - 1) (ℓ - 1) I' →
      liftSet J' ∈ omegaSet k ℓ I := by
    intro J' hJ'; rcases mem_omegaSet_iff.mp hJ' with rfl | hJ'2
    · simp only [liftSet, ↓reduceIte]; exact self_mem_omegaSet k ℓ I
    · have hne : J' ≠ I' := fun hEq ↦ hI'_not_pow (hEq ▸ hJ'2)
      simp only [liftSet, hne, ↓reduceIte]; exact mem_omegaSet_iff.mpr (Or.inr (hins_pow hJ'2))
  have hcomb_and_proj : ∀ {J' : Finset ℕ}, J' ∈ omegaSet (k - 1) (ℓ - 1) I' →
      IsRightComb (insert (yAux (liftSet J')) ((liftSet J').image y)) ∧
        projFinSet (insert (yAux (liftSet J')) ((liftSet J').image y)) =
          insert (δAux J') (J'.image δ) := by
    intro J' hJ'
    set J := liftSet J'
    let m : ℕ := if J' = I' then M else ℓ
    have hJ'card_eq : #J' = k - 2 := card_of_mem_omegaSet hI'card hJ'
    have hJ_eq_ins : J = insert m J' := by
      by_cases hEq : J' = I'
      · subst hEq; simp only [J, liftSet, m, ↓reduceIte]
        exact (Finset.insert_erase hM_mem).symm
      · simp only [J, liftSet, m, hEq, ↓reduceIte]
    have hm_le : m ≤ ℓ := by
      by_cases hEq : J' = I' <;> simp only [m, hEq, ↓reduceIte]
      · exact hM_le
      · exact le_rfl
    have hJ'_lt_m : ∀ u ∈ J', 1 ≤ u ∧ u < m := by
      intro u hu
      rcases mem_omegaSet_iff.mp hJ' with rfl | hJ'2
      · simp only [m, ↓reduceIte]
        obtain ⟨hne, huI⟩ := Finset.mem_erase.mp hu
        exact ⟨(Finset.mem_Icc.mp (hIsub huI)).1, lt_of_le_of_ne (I.le_max' u huI) hne⟩
      · have hne : J' ≠ I' := fun hEq ↦ hI'_not_pow (hEq ▸ hJ'2)
        simp only [m, hne, ↓reduceIte]
        obtain ⟨hu2, huℓ1⟩ := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hJ'2).1 hu)
        exact ⟨by omega, by omega⟩
    let j' : Fin (k - 2) ↪o ℕ := J'.orderEmbOfFin hJ'card_eq
    have hj'_mem : ∀ s : Fin (k - 2), j' s ∈ J' := Finset.orderEmbOfFin_mem J' hJ'card_eq
    let g : Fin k → Fin (2 ^ N) := fun r ↦
      if r.1 = 0 then yAux J
      else if hr : r.1 - 1 < k - 2 then y (j' ⟨r.1 - 1, hr⟩)
      else y m
    have hg0_lt : yAux J < y (j' ⟨0, by omega⟩) := by
      rcases mem_omegaSet_iff.mp hJ' with rfl | hJ'2
      · simp only [J, liftSet, ↓reduceIte]
        exact lt_of_lt_of_le hyI.2.1
          (le_of_strictMono_le hy (hJ'_lt_m _ (hj'_mem _)).1
            ((hJ'_lt_m _ (hj'_mem _)).2.le.trans hm_le))
      · have hne : J' ≠ I' := fun hEq ↦ hI'_not_pow (hEq ▸ hJ'2)
        simp only [J, liftSet, hne, ↓reduceIte]
        obtain ⟨hj2, hjℓ1⟩ := Finset.mem_Icc.mp
          ((Finset.mem_powersetCard.mp hJ'2).1 (hj'_mem ⟨0, by omega⟩))
        exact lt_of_le_of_lt (hyAux (hins_pow hJ'2)).2 (hy (by omega) (by omega))
    have hg : StrictMono g := by
      intro a b hab; rw [Fin.lt_def] at hab
      by_cases ha0 : a.1 = 0
      · have hb0 : b.1 ≠ 0 := by omega
        by_cases hbk : b.1 - 1 < k - 2
        · simp only [g, ha0, hb0, hbk, ↓reduceIte, ↓reduceDIte]
          refine lt_of_lt_of_le hg0_lt (le_of_strictMono_le hy ?_ ?_)
          · exact j'.monotone (Fin.le_def.mpr (Nat.zero_le _))
          · exact (hJ'_lt_m _ (hj'_mem _)).2.le.trans hm_le
        · simp only [g, ha0, hb0, hbk, ↓reduceIte, ↓reduceDIte]
          exact hg0_lt.trans (hy (hJ'_lt_m _ (hj'_mem _)).2 hm_le)
      · have hb0 : b.1 ≠ 0 := by omega
        have hak : a.1 - 1 < k - 2 := by have := b.2; omega
        by_cases hbk : b.1 - 1 < k - 2
        · simp only [g, ha0, hb0, hak, hbk, ↓reduceIte, ↓reduceDIte]
          exact hy (j'.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
            ((hJ'_lt_m _ (hj'_mem _)).2.le.trans hm_le)
        · simp only [g, ha0, hb0, hak, hbk, ↓reduceIte, ↓reduceDIte]
          exact hy (hJ'_lt_m _ (hj'_mem _)).2 hm_le
    have hg_img : Finset.univ.image g = insert (yAux J) (J.image y) := by
      have hJimg : J.image y = insert (y m) (J'.image y) := by rw [hJ_eq_ins, Finset.image_insert]
      rw [hJimg]
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨r, rfl⟩
        by_cases hr0 : r.1 = 0
        · exact Or.inl (by simp [g, hr0])
        · by_cases hrk : r.1 - 1 < k - 2
          · exact Or.inr (Or.inr ⟨j' ⟨r.1 - 1, hrk⟩, hj'_mem _, by simp [g, hr0, hrk]⟩)
          · exact Or.inr (Or.inl (by simp [g, hr0, hrk]))
      · rintro (rfl | rfl | ⟨u, hu, rfl⟩)
        · exact ⟨⟨0, by omega⟩, by simp [g]⟩
        · have hn0 : k - 1 ≠ 0 := by omega
          have hnk : ¬ (k - 1 - 1 < k - 2) := by omega
          exact ⟨⟨k - 1, by omega⟩, by simp [g, hn0, hnk]⟩
        · have huR : u ∈ Set.range j' := by rw [Finset.range_orderEmbOfFin]; exact hu
          rcases huR with ⟨s, rfl⟩
          exact ⟨⟨s.1 + 1, by have := s.2; omega⟩, by simp [g]⟩
    have hstep0 : stepDeltaFin hg ⟨0, by omega⟩ = δAux J' ∧
        δAux J' < δ (j' ⟨0, by omega⟩) := by
      have hg_zero : g ⟨0, by omega⟩ = yAux J := rfl
      have hk2_pos : 0 < k - 2 := by omega
      have hg_one : g ⟨0 + 1, by omega⟩ = y (j' ⟨0, hk2_pos⟩) := by simp [g, hk2_pos]
      rcases mem_omegaSet_iff.mp hJ' with rfl | hJ'2
      · have hj'0_eq1 : j' ⟨0, hk2_pos⟩ = 1 := by
          rw [Finset.orderEmbOfFin_zero hJ'card_eq hk2_pos]
          exact le_antisymm (Finset.min'_le _ _ h1I')
            (Finset.le_min' _ _ _ fun u hu ↦ (hJ'_lt_m u hu).1)
        have hstepEq : stepDeltaFin hg ⟨0, by omega⟩ = δAux I' := by
          apply Fin.ext; apply Nat.add_right_cancel (m := 1)
          rw [val_stepDeltaFin_add_one hg ⟨0, by omega⟩]
          dsimp only
          rw [hg_zero, hg_one, hj'0_eq1, hδAux_I', hδ_val (by omega)]
          simp only [J, liftSet, ↓reduceIte]
          rw [delta_def, delta_def, hyI.2.2]
        exact ⟨hstepEq, by rw [hδAux_I', hj'0_eq1]; exact hδ_mono (by omega) (by omega)⟩
      · have hne : J' ≠ I' := fun hEq ↦ hI'_not_pow (hEq ▸ hJ'2)
        obtain ⟨hj2, hjℓ1⟩ := Finset.mem_Icc.mp
          ((Finset.mem_powersetCard.mp hJ'2).1 (hj'_mem ⟨0, hk2_pos⟩))
        obtain ⟨_, hyJ1⟩ := hyAux (hins_pow hJ'2)
        have hstepEq : stepDeltaFin hg ⟨0, by omega⟩ = δAux J' := by
          apply Fin.ext; apply Nat.add_right_cancel (m := 1)
          rw [val_stepDeltaFin_add_one hg ⟨0, by omega⟩]
          dsimp only
          rw [hg_zero, hg_one]
          have hvAux : (δAux J').val + 1 = delta (yAux (insert ℓ J')) (y ℓ) := by
            have hJ'2' : J' ∈ (Finset.Icc 2 (ℓ - 1)).powersetCard (k - 2) := hJ'2
            simp only [δAux, hJ'2', ↓reduceDIte]; exact val_deltaFin_add_one _
          rw [hvAux]
          simp only [J, liftSet, hne, ↓reduceIte]
          rw [delta_eq_min_of_le hyJ1 (hy (by omega) (by omega)).le,
            delta_eq_min_of_le hyJ1 (hy (by omega) le_rfl).le,
            hY_succ (by omega : 1 < j' ⟨0, hk2_pos⟩) (by omega),
            hY_succ (by omega : 1 < ℓ) le_rfl]
        exact ⟨hstepEq, lt_of_le_of_lt (hδAux_bounds hJ'2).2 (hδ_mono (by omega) hjℓ1)⟩
    have hstep_succ : ∀ s : Fin (k - 2),
        stepDeltaFin hg ⟨s.1 + 1, by have := s.2; omega⟩ = δ (j' s) := by
      intro s
      apply Fin.ext; apply Nat.add_right_cancel (m := 1)
      have hjs_lt := (hJ'_lt_m _ (hj'_mem s)).2
      rw [val_stepDeltaFin_add_one hg ⟨s.1 + 1, by have := s.2; omega⟩,
        hδ_val (lt_of_lt_of_le hjs_lt hm_le)]
      dsimp only
      have hg_s : g ⟨s.1 + 1, by have := s.2; omega⟩ = y (j' s) := by simp [g]
      rw [hg_s]
      by_cases hs1 : s.1 + 1 < k - 2
      · have hg_s1 : g ⟨s.1 + 1 + 1, by have := s.2; omega⟩ = y (j' ⟨s.1 + 1, hs1⟩) := by
          simp [g, hs1]
        rw [hg_s1]
        exact hY_succ (j'.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
          ((hJ'_lt_m _ (hj'_mem _)).2.le.trans hm_le)
      · have hg_s1 : g ⟨s.1 + 1 + 1, by have := s.2; omega⟩ = y m := by
          simp [g, hs1]
        rw [hg_s1]
        exact hY_succ hjs_lt hm_le
    have hcomb : IsRightComb (Finset.univ.image g) := by
      rw [isRightComb_image_iff_of_strictMono hg]
      refine ⟨by omega, fun i hi ↦ ?_⟩
      by_cases hi0 : i = 0
      · subst hi0
        have hltF : stepDeltaFin hg ⟨0, by omega⟩ < stepDeltaFin hg ⟨1, by omega⟩ := by
          rw [hstep0.1, hstep_succ ⟨0, by omega⟩]; exact hstep0.2
        have hv0 : (stepDeltaFin hg ⟨0, by omega⟩).val + 1 =
            delta (g ⟨0, by omega⟩) (g ⟨0 + 1, by omega⟩) :=
          val_stepDeltaFin_add_one hg ⟨0, by omega⟩
        have hv1 : (stepDeltaFin hg ⟨1, by omega⟩).val + 1 =
            delta (g ⟨0 + 1, by omega⟩) (g ⟨0 + 2, hi⟩) :=
          val_stepDeltaFin_add_one hg ⟨1, by omega⟩
        have := Fin.lt_def.mp hltF; omega
      · set s := i - 1
        have hlt_j : j' ⟨s, by omega⟩ < j' ⟨s + 1, by omega⟩ :=
          j'.strictMono (Fin.lt_def.mpr (by dsimp; omega))
        have hj_le : j' ⟨s + 1, by omega⟩ ≤ ℓ - 1 := by
          have := (hJ'_lt_m _ (hj'_mem ⟨s + 1, by omega⟩)).2; omega
        have hltF : stepDeltaFin hg ⟨i, by omega⟩ < stepDeltaFin hg ⟨i + 1, by omega⟩ := by
          have hi_eq : (⟨i, by omega⟩ : Fin (k - 1)) = ⟨s + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hi1_eq : (⟨i + 1, by omega⟩ : Fin (k - 1)) = ⟨(s + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hi_eq, hi1_eq, hstep_succ ⟨s, by omega⟩, hstep_succ ⟨s + 1, by omega⟩]
          exact hδ_mono hlt_j hj_le
        have hv0 : (stepDeltaFin hg ⟨i, by omega⟩).val + 1 =
            delta (g ⟨i, by omega⟩) (g ⟨i + 1, by omega⟩) :=
          val_stepDeltaFin_add_one hg ⟨i, by omega⟩
        have hv1 : (stepDeltaFin hg ⟨i + 1, by omega⟩).val + 1 =
            delta (g ⟨i + 1, by omega⟩) (g ⟨i + 2, hi⟩) :=
          val_stepDeltaFin_add_one hg ⟨i + 1, by omega⟩
        have := Fin.lt_def.mp hltF; omega
    rw [← hg_img]
    refine ⟨hcomb, ?_⟩
    rw [projFinSet_image_eq_stepDeltaFin hg]
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr0 : r.1 = 0
      · have hrEq : r = ⟨0, by omega⟩ := Fin.ext hr0
        exact Or.inl (by rw [hrEq]; exact hstep0.1)
      · let s : Fin (k - 2) := ⟨r.1 - 1, by have := r.2; omega⟩
        have hrEq : r = ⟨s.1 + 1, by have := s.2; omega⟩ := Fin.ext (by dsimp [s]; omega)
        exact Or.inr ⟨j' s, hj'_mem s, by rw [hrEq]; exact (hstep_succ s).symm⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨⟨0, by omega⟩, hstep0.1⟩
      · have huR : u ∈ Set.range j' := by rw [Finset.range_orderEmbOfFin]; exact hu
        rcases huR with ⟨s, rfl⟩
        exact ⟨⟨s.1 + 1, by have := s.2; omega⟩, hstep_succ s⟩
  let VF : Finset (Fin N) :=
    (Finset.Iic (ℓ - 1)).image δ ∪ (omegaSet (k - 1) (ℓ - 1) I').image δAux
  have hδ_mem : ∀ {i : ℕ}, i ≤ ℓ - 1 → δ i ∈ VF := fun {i} hi ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr hi))
  have hδAux_mem : ∀ {J' : Finset ℕ}, J' ∈ omegaSet (k - 1) (ℓ - 1) I' → δAux J' ∈ VF :=
    fun {J'} hJ' ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hJ')
  let xSub : ℕ → {v : Fin N // v ∈ VF} := fun i ↦
    if hi : i ≤ ℓ - 1 then ⟨δ i, hδ_mem hi⟩ else ⟨δ 0, hδ_mem (Nat.zero_le _)⟩
  let xAuxSub : Finset ℕ → {v : Fin N // v ∈ VF} := fun J' ↦
    if hJ' : J' ∈ omegaSet (k - 1) (ℓ - 1) I' then ⟨δAux J', hδAux_mem hJ'⟩
    else ⟨δ 0, hδ_mem (Nat.zero_le _)⟩
  let valEmb : {v : Fin N // v ∈ VF} ↪ Fin N := Function.Embedding.subtype (· ∈ VF)
  have hedge_map : ∀ {J' : Finset ℕ}, J' ∈ omegaSet (k - 1) (ℓ - 1) I' →
      (insert (xAuxSub J') (J'.image xSub)).map valEmb = insert (δAux J') (J'.image δ) := by
    intro J' hJ'
    have hJ'sub := subset_Icc_one_of_mem_omegaSet hI'sub hJ'
    rw [Finset.map_insert, Finset.map_eq_image, Finset.image_image]
    have hhead : valEmb (xAuxSub J') = δAux J' := by simp only [xAuxSub, hJ', ↓reduceDIte]; rfl
    rw [hhead]; congr 1; refine Finset.image_congr fun j hj ↦ ?_
    have hjle : j ≤ ℓ - 1 := (Finset.mem_Icc.mp (hJ'sub hj)).2
    dsimp only [Function.comp_apply]; simp only [xSub, hjle, ↓reduceDIte]; rfl
  let F : OrderedHypergraph.{0} (k - 1) :=
    { V := {v : Fin N // v ∈ VF}
      toUniformHypergraph :=
        { edges :=
            (omegaSet (k - 1) (ℓ - 1) I').image (fun J' ↦ insert (xAuxSub J') (J'.image xSub))
          edge_card := by
            intro e he; rcases Finset.mem_image.mp he with ⟨J', hJ', rfl⟩
            obtain ⟨hRJ, hprojEq⟩ := hcomb_and_proj hJ'
            have hcardYJ : #(insert (yAux (liftSet J')) ((liftSet J').image y)) = k :=
              card_insert_of_mem_omegaSet (by omega) hI hy hyI.2.1
                (fun K hK ↦ (hyAux hK).2) (hlift_mem hJ')
            rw [← Finset.card_map valEmb, hedge_map hJ', ← hprojEq,
              card_projFinSet_of_comb (Or.inr hRJ), hcardYJ] } }
  let fEmb : F.V ↪o Fin N := OrderEmbedding.subtype (· ∈ VF)
  have hxSub_mono : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ - 1 → xSub i < xSub j := by
    intro i j hij hj
    have hi : i ≤ ℓ - 1 := by omega
    simp only [xSub, hi, hj, ↓reduceDIte]
    exact hδ_mono hij hj
  have hxAuxSub_I' : xAuxSub I' = xSub 0 := by
    have hI'om : I' ∈ omegaSet (k - 1) (ℓ - 1) I' := self_mem_omegaSet _ _ _
    ext1; simp only [xAuxSub, xSub, hI'om, Nat.zero_le (ℓ - 1), ↓reduceDIte, hδAux_I']
  have hxAuxSub_bounds : ∀ ⦃J' : Finset ℕ⦄, J' ∈ (Finset.Icc 2 (ℓ - 1)).powersetCard (k - 2) →
      xSub 0 ≤ xAuxSub J' ∧ xAuxSub J' ≤ xSub 1 := by
    intro J' hJ'
    have hJ'om : J' ∈ omegaSet (k - 1) (ℓ - 1) I' := mem_omegaSet_iff.mpr (Or.inr hJ')
    have h1le : 1 ≤ ℓ - 1 := by omega
    obtain ⟨h1, h2⟩ := hδAux_bounds hJ'
    simp only [xAuxSub, xSub, hJ'om, Nat.zero_le (ℓ - 1), h1le, ↓reduceDIte]
    exact ⟨h1, h2⟩
  refine ⟨F, ?_, fEmb, xSub, xAuxSub, ?_, hxSub_mono, hxAuxSub_I', hxAuxSub_bounds, ?_⟩
  · rw [mem_FFamily_iff]
    refine ⟨xSub, xAuxSub, hxSub_mono, hxAuxSub_I', ?_, ?_, ?_⟩
    · intro J' hJ'
      exact hxAuxSub_bounds (by simpa [show k - 1 - 1 = k - 2 by omega] using hJ')
    · ext ⟨v, hv⟩
      simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_image, Finset.mem_Iic]
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · rcases Finset.mem_image.mp hv1 with ⟨i, hi, rfl⟩
        rw [Finset.mem_Iic] at hi
        exact Or.inl ⟨i, hi, by simp only [xSub, hi, ↓reduceDIte]⟩
      · rcases Finset.mem_image.mp hv2 with ⟨J', hJ', rfl⟩
        exact Or.inr ⟨J', hJ', by simp only [xAuxSub, hJ', ↓reduceDIte]⟩
    · ext e
      change e ∈ (omegaSet (k - 1) (ℓ - 1) I').image
        (fun J' ↦ insert (xAuxSub J') (J'.image xSub)) ↔ _
      simp only [Finset.mem_image]
      refine exists_congr fun J' ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        (subst h; ext a; simp only [Finset.mem_insert, Finset.mem_image])
  · rw [isMonoOrdCopy_iff]; intro e he
    change e ∈ (omegaSet (k - 1) (ℓ - 1) I').image
      (fun J' ↦ insert (xAuxSub J') (J'.image xSub)) at he
    rcases Finset.mem_image.mp he with ⟨J', hJ', rfl⟩
    obtain ⟨hRJ, hprojEq⟩ := hcomb_and_proj hJ'
    have hcardYJ : #(insert (yAux (liftSet J')) ((liftSet J').image y)) = k :=
      card_insert_of_mem_omegaSet (by omega) hI hy hyI.2.1
        (fun K hK ↦ (hyAux hK).2) (hlift_mem hJ')
    have hcJ := hcol (hlift_mem hJ') hcardYJ
    rw [chi4_of_isRightComb hk c _ hRJ] at hcJ
    have hmapEq : (insert (xAuxSub J') (J'.image xSub)).map fEmb.toEmbedding =
        projFinSet (insert (yAux (liftSet J')) ((liftSet J').image y)) := by
      change (insert (xAuxSub J') (J'.image xSub)).map valEmb = _
      rw [hedge_map hJ', hprojEq]
    exact (congrArg c (Subtype.ext hmapEq)).trans hcJ
  · rw [← hδ_proj]
    refine Finset.image_congr fun i hi ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Iic] at hi
    simp only [xSub, hi, ↓reduceDIte]; rfl

/-- Monochromatic ordered copy projection for right combs: under the hypotheses of
`prop_rightProjection_with_proj`, $c^{-1}(\alpha)$ contains a monochromatic ordered copy of some
member $F \in \mathcal{F}_{I \setminus \{\max I\}}^{(k-1)}(\ell - 1)$. -/
theorem prop_rightProjection {N k ℓ : ℕ} (hk : 4 ≤ k) (hkℓ : k ≤ ℓ)
    {I : Finset ℕ} (hI : I ∈ (Finset.Icc 1 ℓ).powersetCard (k - 1)) (h1I : 1 ∈ I)
    (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4) {α : ZMod 4}
    {y : ℕ → Fin (2 ^ N)} (hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j)
    (hY : IsRightComb ((Finset.Iic ℓ).image y))
    {yAux : Finset ℕ → Fin (2 ^ N)}
    (hyAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) →
      y 0 ≤ yAux J ∧ yAux J ≤ y 1)
    (hyI : y 0 ≤ yAux I ∧ yAux I < y 1 ∧ gca (yAux I) (y 1) = gca (y 0) (y 1))
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k ℓ I →
      ∀ (he : #(insert (yAux J) (J.image y)) = k),
        chi4 hk c ⟨insert (yAux J) (J.image y), he⟩ = α)
    (hIne : I.Nonempty := ⟨1, h1I⟩) :
    ∃ F ∈ FFamily.{0} (k - 1) (ℓ - 1) (I.erase (I.max' hIne)),
      ContainsMonoOrdCopy F c α := by
  obtain ⟨F, hF, f, _, _, hf, _⟩ :=
    prop_rightProjection_with_proj hk hkℓ hI h1I c hy hY hyAux hyI hcol hIne
  exact ⟨F, hF, containsMonoOrdCopy_iff.mpr ⟨f, hf⟩⟩

/-! ### 3. Base Case $k = 3$ -/

/-- If an ordered copy of $F \in \mathcal{F}_{\{1, 2\}}^{(3)}(n)$ ($n \ge 2$) in
$\mathrm{Fin}(2^N)$ has all edges colored in $\{0, 1\}$ under `chi3 c`, then its distinguished leaf
set $\{x_0 < x_1 < \cdots < x_n\}$ forms a left comb. -/
theorem baseCase_isLeftComb {N n : ℕ} (hn : 2 ≤ n)
    {c : {e : Finset (Fin N) // #e = 2} → Fin 2}
    {F : OrderedHypergraph.{u} 3} {x : ℕ → F.V} {xAux : Finset ℕ → F.V}
    (hxMono : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    (hxI : xAux {1, 2} = x 0)
    (hxAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard 2 →
      x 0 ≤ xAux J ∧ xAux J ≤ x 1)
    (hedges : F.edges =
      (by classical exact (omegaSet 3 n {1, 2}).image (fun J ↦ insert (xAux J) (J.image x))))
    (f : F.V ↪o Fin (2 ^ N))
    (hcol : ∀ (e : Finset F.V) (he : e ∈ F.edges),
      chi3 c ⟨e.map f.toEmbedding, (Finset.card_map _).trans (F.edge_card e he)⟩ = 0 ∨
        chi3 c ⟨e.map f.toEmbedding, (Finset.card_map _).trans (F.edge_card e he)⟩ = 1) :
    IsLeftComb ((Finset.Iic n).image (fun i ↦ f (x i))) := by
  classical
  let y : ℕ → Fin (2 ^ N) := fun i ↦ f (x i)
  let yAux : Finset ℕ → Fin (2 ^ N) := fun J ↦ f (xAux J)
  have hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → y i < y j := fun i j hij hj ↦
    f.strictMono (hxMono hij hj)
  have hedge_comb : ∀ {J : Finset ℕ}, J ∈ omegaSet 3 n {1, 2} →
      IsLeftComb (insert (yAux J) (J.image y)) := by
    intro J hJ
    let eF : Finset F.V := insert (xAux J) (J.image x)
    have heF_mem : eF ∈ F.edges := by
      rw [hedges]; exact Finset.mem_image_of_mem _ hJ
    have hmap : eF.map f.toEmbedding = insert (yAux J) (J.image y) := by
      rw [Finset.map_insert, Finset.map_eq_image, Finset.image_image]; rfl
    have hL : IsLeftComb (eF.map f.toEmbedding) :=
      isLeftComb_of_chi3_mem_zero_one (hcol eF heF_mem)
    rwa [hmap] at hL
  have hind : ∀ m : ℕ, 2 ≤ m → m ≤ n → IsLeftComb ((Finset.Iic m).image y) := by
    intro m hm2
    induction m, hm2 using Nat.le_induction with
    | base =>
      intro _
      have h12 : ({1, 2} : Finset ℕ) ∈ omegaSet 3 n {1, 2} := self_mem_omegaSet 3 n {1, 2}
      have hL0 := hedge_comb h12
      have hsetEq : insert (yAux {1, 2}) (({1, 2} : Finset ℕ).image y) =
          (Finset.Iic 2).image y := by
        have hyI : yAux {1, 2} = y 0 := congrArg f hxI
        rw [hyI]; ext v
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_singleton, Finset.mem_Iic]
        constructor
        · rintro (rfl | ⟨j, rfl | rfl, rfl⟩)
          · exact ⟨0, by omega, rfl⟩
          · exact ⟨1, by omega, rfl⟩
          · exact ⟨2, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨1, Or.inl rfl, rfl⟩
          · exact Or.inr ⟨2, Or.inr rfl, rfl⟩
      rwa [← hsetEq]
    | succ m hm2 ih =>
      intro hmn
      have hy_m : ∀ ⦃i j : ℕ⦄, i < j → j ≤ m → y i < y j := fun i j hij hj ↦
        hy hij (by omega)
      have hLC_m : IsLeftComb (Finset.univ.image (natSeqOrderEmb m hy_m)) :=
        (image_Iic_eq_univ_image_natSeqOrderEmb m hy_m) ▸ ih (by omega)
      have hy_m1 : ∀ ⦃i j : ℕ⦄, i < j → j ≤ m + 1 → y i < y j := fun i j hij hj ↦
        hy hij (by omega)
      rw [image_Iic_eq_univ_image_natSeqOrderEmb (m + 1) hy_m1,
        isLeftComb_image_iff_of_strictMono (natSeqOrderEmb (m + 1) hy_m1).strictMono]
      refine ⟨by omega, fun i hi ↦ ?_⟩
      by_cases hi_lt : i + 2 < m + 1
      · have hprev := ((isLeftComb_image_iff_of_strictMono (natSeqOrderEmb m hy_m).strictMono).mp
          hLC_m).2 i hi_lt
        simpa only [natSeqOrderEmb_apply] using hprev
      · have hi_eq : i = m - 1 := by omega
        subst hi_eq
        simp only [natSeqOrderEmb_apply]
        rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]
        let J : Finset ℕ := {m, m + 1}
        have hJpow : J ∈ (Finset.Icc 2 n).powersetCard 2 := by
          rw [Finset.mem_powersetCard]; refine ⟨?_, Finset.card_pair (by omega)⟩
          intro u hu; simp only [J, Finset.mem_insert, Finset.mem_singleton] at hu
          rw [Finset.mem_Icc]; rcases hu with rfl | rfl <;> omega
        obtain ⟨hxJ0, hxJ1⟩ := hxAux hJpow
        have hyJ0 : y 0 ≤ yAux J := f.monotone hxJ0
        have hyJ1 : yAux J ≤ y 1 := f.monotone hxJ1
        have hLJ : IsLeftComb ({yAux J, y m, y (m + 1)} : Finset (Fin (2 ^ N))) := by
          have hL := hedge_comb (mem_omegaSet_iff.mpr (Or.inr hJpow))
          have himgJ : J.image y = {y m, y (m + 1)} := by simp [J]
          rwa [himgJ] at hL
        have hdel_edge : delta (y m) (y (m + 1)) < delta (yAux J) (y m) :=
          (isLeftComb_and_isRightComb_triple_iff
            (lt_of_le_of_lt hyJ1 (hy (by omega) (by omega)))
            (hy (by omega) hmn)).1.mp hLJ
        have h1m_eq : delta (y 1) (y m) = delta (y (m - 1)) (y m) := by
          have h := (IsLeftComb.gca_eq_pred (natSeqOrderEmb m hy_m).strictMono hLC_m
            (Fin.lt_def.mpr (by dsimp; omega) : (⟨1, by omega⟩ : Fin (m + 1)) < ⟨m, by omega⟩)).2
          simpa only [natSeqOrderEmb_apply] using h
        have h_anti : delta (y (m - 1)) (y m) < delta (y 0) (y 1) := by
          have hltF := IsLeftComb.stepDeltaFin_strictAnti (natSeqOrderEmb m hy_m).strictMono hLC_m
            (Fin.lt_def.mpr (by dsimp; omega) : (⟨0, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩)
          have hv0 := val_stepDeltaFin_add_one (natSeqOrderEmb m hy_m).strictMono ⟨0, by omega⟩
          have hvm := val_stepDeltaFin_add_one (natSeqOrderEmb m hy_m).strictMono ⟨m - 1, by omega⟩
          simp only [natSeqOrderEmb_apply] at hv0 hvm
          change _ = delta (y 0) (y 1) at hv0
          rw [show m - 1 + 1 = m by omega] at hvm
          have := Fin.lt_def.mp hltF; omega
        have h01_le : delta (y 0) (y 1) ≤ delta (yAux J) (y 1) := by
          have hmin := delta_eq_min_of_le hyJ0 hyJ1; omega
        have hminJ := delta_eq_min_of_le hyJ1 (@hy 1 m (by omega) (by omega)).le
        omega
  exact hind n hn le_rfl

/-- Base stepping-up property for $k = 3$: for all positive integers $N \ge n > t$, if
$c : [N]^{(2)} \to \{0, 1\}$ contains no monochromatic $K_t^{(2)}$, then
`chi3 c` avoids monochromatic copies of members of $\mathcal{F}_{\{1, 2\}}^{(3)}(n)$ in colors
$\{0, 1\}$ and avoids monochromatic copies of members of
$\mathrm{rev}\,\mathcal{F}_{\{1, 2\}}^{(3)}(n)$ in colors $\{2, 3\}$. -/
theorem prop_baseCase {N n t : ℕ} (ht : 1 ≤ t) (htn : t < n) (hnN : n ≤ N)
    {c : {e : Finset (Fin N) // #e = 2} → Fin 2}
    (hnoClique : ∀ (β : Fin 2) (S : Finset (Fin N)), #S = t → ¬ Finset.IsUniformMono 2 c β S) :
    (∀ F ∈ FFamily.{u} 3 n {1, 2}, ∀ α : ZMod 4,
      (α = 0 ∨ α = 1) → ¬ ContainsMonoOrdCopy F (chi3 c) α) ∧
    (∀ F ∈ revFFamily.{u} 3 n {1, 2}, ∀ α : ZMod 4,
      (α = 2 ∨ α = 3) → ¬ ContainsMonoOrdCopy F (chi3 c) α) := by
  by_cases ht1 : t = 1
  · subst ht1
    have hN0 : 0 < N := by omega
    exfalso
    refine hnoClique 0 {⟨0, hN0⟩} (Finset.card_singleton _)
      (Finset.isUniformMono_iff.mpr fun e heCard heSub ↦ ?_)
    have hle := Finset.card_le_card heSub
    simp only [Finset.card_singleton] at hle; omega
  · have hn3 : 3 ≤ n := by omega
    have hpartA : ∀ F ∈ FFamily.{u} 3 n {1, 2}, ∀ α : ZMod 4,
        (α = 0 ∨ α = 1) → ¬ ContainsMonoOrdCopy F (chi3 c) α := by
      intro F hF α hα01 hcopy
      classical
      rcases mem_FFamily_iff.mp hF with ⟨x, xAux, hxMono, hxI, hxAux, _, hedges⟩
      rcases containsMonoOrdCopy_iff.mp hcopy with ⟨f, hf⟩
      rw [isMonoOrdCopy_iff] at hf
      have hcol_F : ∀ (e : Finset F.V) (he : e ∈ F.edges),
          chi3 c ⟨e.map f.toEmbedding, (Finset.card_map _).trans (F.edge_card e he)⟩ = 0 ∨
            chi3 c ⟨e.map f.toEmbedding, (Finset.card_map _).trans (F.edge_card e he)⟩ = 1 := by
        intro e he; rw [hf e he]; exact hα01
      let y : ℕ → Fin (2 ^ N) := fun i ↦ f (x i)
      let yAux : Finset ℕ → Fin (2 ^ N) := fun J ↦ f (xAux J)
      have hy : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → y i < y j := fun i j hij hj ↦
        f.strictMono (hxMono hij hj)
      have hLY : IsLeftComb ((Finset.Iic n).image y) :=
        baseCase_isLeftComb (by omega) hxMono hxI hxAux hedges f hcol_F
      have hyAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard 2 →
          y 0 ≤ yAux J ∧ yAux J ≤ y 1 := fun J hJ ↦
        ⟨f.monotone (hxAux hJ).1, f.monotone (hxAux hJ).2⟩
      have hcol_aux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard 2 →
          ∀ (he : #(insert (yAux J) (J.image y)) = 3),
            chi3 c ⟨insert (yAux J) (J.image y), he⟩ = α := by
        intro J hJ he
        let eF : Finset F.V := insert (xAux J) (J.image x)
        have heF_mem : eF ∈ F.edges := by
          rw [hedges]; exact Finset.mem_image_of_mem _ (mem_omegaSet_iff.mpr (Or.inr hJ))
        have hmap : insert (yAux J) (J.image y) = eF.map f.toEmbedding := by
          rw [Finset.map_insert, Finset.map_eq_image, Finset.image_image]; rfl
        exact (congrArg (chi3 c) (Subtype.ext hmap)).trans (hf eF heF_mem)
      obtain ⟨hcardP, β, _, hmonoP⟩ := prop_leftComb_chi3 hn3 c hy hLY hyAux hcol_aux
      obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq (s := projFinSet
        (((Finset.Iic n).image y).erase (y 0))) (n := t) (by rw [hcardP]; omega)
      exact hnoClique β S hScard (hmonoP.subset hSP)
    refine ⟨hpartA, fun F hF α hα23 hcopy ↦ ?_⟩
    have hFrev : F.rev ∈ FFamily.{u} 3 n {1, 2} := mem_revFFamily_iff.mp hF
    rcases hα23 with rfl | rfl
    · exact hpartA F.rev hFrev 1 (Or.inr rfl) hcopy.rev_of_chi3_eq_two
    · exact hpartA F.rev hFrev 0 (Or.inl rfl) hcopy.rev_of_chi3_eq_three

end Papers.arxiv_2603_06799
