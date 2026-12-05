module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 5-torus for odd modulus", arXiv:2604.27140, https://arxiv.org/abs/2604.27140v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27140.LongWrapReturn
public import Papers.arxiv_2604_27140.MatchingAndReturn
public import Papers.arxiv_2604_27140.NormalRowReturn

/-!
# First-Return Table, Induced Cycle, Splice Lemma, and Main Hamilton Decomposition Theorem

This module completes the formalization of SangHyun Park,
*Hamilton decompositions of the directed 5-torus for odd modulus* (`arXiv:2604.27140`),
assembling the results of Sections 1, 7, 8, and 9:

1. **First-return table on the $p = 2$ section $\Sigma$** (Section 7):
   - The section carrier `SectionSigma m := {w : RootFlat m // inSectionSigma w}`, its coordinate
     equivalence `sectionEquiv m` and cardinality `card_sectionSigma` ($|\Sigma| = m(m - 1)$).
   - The first-return map `firstReturnPhi` ($\Phi$) and first-return time `firstReturnTime`
     ($\ell$), together with `first_return_table` combining normal-row, short last-row, and
     long-wrap returns.
2. **Induced cycle and total excursion length** (Section 8):
   - `firstReturnPhi_isSingleCycle`: $\Phi$ is a single $m(m - 1)$-cycle on $\Sigma$ for odd
     $m \ge 5$.
   - `sum_firstReturnTime`: $\sum_{w \in \Sigma} \ell(w) = m^4$ for odd $m \ge 5$.
   - `induced_map_splice`: general induced-map splice lemma on any finite set.
   - `cycle_lemma_ge5`: $G$ is a single $m^4$-cycle on $A_m$ for every odd $m \ge 5$.
3. **Main theorem** (Sections 1 & 9):
   - `IsHamiltonCycleDigraph` and `HasDirectedHamiltonDecomposition`.
   - `colorArcSet_partition`, `colorDigraph_hamilton_decomposition`,
     `hamilton_decomposition_directedTorus5`, and `hamilton_decomposition_directedTorus5_cayley`.
-/

public section

namespace Papers.arxiv_2604_27140

open Finset Function

/-! ### Section 7: The Return Section $\Sigma$ and First-Return Table (`lem:firstreturn`) -/

/-- Decidability of membership in the $p = 2$ return section $\Sigma$. -/
instance instDecidablePredInSectionSigma (m : ℕ) :
    DecidablePred (inSectionSigma (m := m)) :=
  fun w ↦ decidable_of_iff (w.1 0 = 0 ∧ w.1 3 = 0 ∧ w.1 4 ≠ 0) (inSectionSigma_iff w).symm

/-- The $p = 2$ return section $\Sigma = \{w \in A_m : p(Z(w)) = 2\}$ (`d5_odd.tex:386`). -/
abbrev SectionSigma (m : ℕ) : Type :=
  {w : RootFlat m // inSectionSigma w}

/-- The coordinate parameter space $\{(a, b) \in (\mathbb{Z}_m)^2 : a + b \ne 0\}$ for $\Sigma$. -/
abbrev SigmaCoords (m : ℕ) : Type :=
  {p : ZMod m × ZMod m // p.1 + p.2 ≠ 0}

/-- Equivalence parameterizing $\Sigma$ by $(a, b) \in (\mathbb{Z}_m)^2$ with $a + b \ne 0$
via $w(a, b) = (0, a, b, 0, -a - b)$ (`d5_odd.tex:388`). -/
def sectionEquiv (m : ℕ) : SigmaCoords m ≃ SectionSigma m where
  toFun p := ⟨sectionPoint m p.1.1 p.1.2, (inSectionSigma_sectionPoint_iff p.1.1 p.1.2).mpr p.2⟩
  invFun w := ⟨(w.1.1 1, w.1.1 2), (eq_sectionPoint_of_inSectionSigma w.2).2⟩
  left_inv p := by
    apply Subtype.ext
    ext <;> simp
  right_inv w := by
    apply Subtype.ext
    exact (eq_sectionPoint_of_inSectionSigma w.2).1.symm

@[simp]
theorem sectionEquiv_apply_val (m : ℕ) (p : SigmaCoords m) :
    (sectionEquiv m p).1 = sectionPoint m p.1.1 p.1.2 := by rfl

@[simp]
theorem sectionEquiv_symm_apply_val (m : ℕ) (w : SectionSigma m) :
    ((sectionEquiv m).symm w).1 = (w.1.1 1, w.1.1 2) := by rfl

/-- The return section $\Sigma$ has cardinality $|\Sigma| = m(m - 1)$ (`d5_odd.tex:390`). -/
theorem card_sectionSigma (m : ℕ) [NeZero m] :
    Fintype.card (SectionSigma m) = m * (m - 1) := by
  rw [← Fintype.card_congr (sectionEquiv m), Fintype.card_subtype]
  let emb : (Σ _ : ZMod m, ZMod m) ↪ ZMod m × ZMod m :=
    ⟨fun x ↦ (x.2, x.1), fun x y h ↦ by
      cases x; cases y
      simp only [Prod.mk.injEq] at h
      exact Sigma.ext h.2 (heq_of_eq h.1)⟩
  have hfilter :
      (Finset.univ.filter fun p : ZMod m × ZMod m ↦ p.1 + p.2 ≠ 0) =
        ((Finset.univ : Finset (ZMod m)).sigma
          (fun b ↦ (Finset.univ : Finset (ZMod m)).erase (-b))).map emb := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_erase, emb, Sigma.exists]
    constructor
    · intro hab
      refine ⟨b, a, ⟨?_, trivial⟩, rfl⟩
      intro h
      exact hab (by rw [h, neg_add_cancel])
    · rintro ⟨b', a', ⟨hne, _⟩, hEq⟩ h
      have h1 : a' = a := congrArg Prod.fst hEq
      have h2 : b' = b := congrArg Prod.snd hEq
      subst h1; subst h2
      exact hne (eq_neg_of_add_eq_zero_left h)
  rw [hfilter, Finset.card_map, Finset.card_sigma]
  have hterm : ∀ b : ZMod m, ((Finset.univ : Finset (ZMod m)).erase (-b)).card = m - 1 := by
    intro b
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  simp [hterm, ZMod.card]

/-- Coordinate formula for the first-return map $\Phi(a, b)$ on $\Sigma$
(`d5_odd.tex:396-434`). -/
def phiCoords (m : ℕ) (p : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if p.2 ≠ -1 then (normalRowNextA m p.1 p.2, p.2 + 1)
  else if p.1 = 0 then (1, 0)
  else (p.1, 0)

theorem phiCoords_of_snd_ne_neg_one {m : ℕ} {a b : ZMod m} (hb : b ≠ -1) :
    phiCoords m (a, b) = (normalRowNextA m a b, b + 1) := by
  simp [phiCoords, hb]

theorem phiCoords_zero_neg_one (m : ℕ) :
    phiCoords m (0, -1) = (1, 0) := by
  simp [phiCoords]

theorem phiCoords_of_snd_eq_neg_one_ne_zero {m : ℕ} {a : ZMod m} (ha : a ≠ 0) :
    phiCoords m (a, -1) = (a, 0) := by
  simp [phiCoords, ha]

/-- Coordinate formula for the first-return time $\ell(a, b)$ on $\Sigma$
(`d5_odd.tex:410-433`). -/
def returnTimeCoords (m : ℕ) (p : ZMod m × ZMod m) : ℕ :=
  if p.2 ≠ -1 then normalRowReturnTime m p.1 p.2
  else if p.1 = 0 then m ^ 3 - (m - 1) * (m - 2)
  else m - 1

theorem returnTimeCoords_of_snd_ne_neg_one {m : ℕ} {a b : ZMod m} (hb : b ≠ -1) :
    returnTimeCoords m (a, b) = normalRowReturnTime m a b := by
  simp [returnTimeCoords, hb]

theorem returnTimeCoords_zero_neg_one (m : ℕ) :
    returnTimeCoords m (0, -1) = m ^ 3 - (m - 1) * (m - 2) := by
  simp [returnTimeCoords]

theorem returnTimeCoords_of_snd_eq_neg_one_ne_zero {m : ℕ} {a : ZMod m} (ha : a ≠ 0) :
    returnTimeCoords m (a, -1) = m - 1 := by
  simp [returnTimeCoords, ha]

private theorem natCast_ne_zero_of_pos_lt' {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    (k : ZMod m) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd hk0 h) (by omega)

/-- For odd $m \ge 5$, `phiCoords m` preserves the section condition $a + b \ne 0$. -/
theorem phiCoords_sum_ne_zero {m : ℕ} (hodd : Odd m) (hm : 5 ≤ m)
    {a b : ZMod m} (hab : a + b ≠ 0) :
    (phiCoords m (a, b)).1 + (phiCoords m (a, b)).2 ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  have hm_eq : 2 * halfTurn m + 1 = m := two_mul_halfTurn_add_one hodd
  have hh_ge2 : 2 ≤ halfTurn m := two_le_halfTurn hm
  have hh_cast : 2 * (halfTurn m : ZMod m) + 1 = 0 := two_mul_halfTurn_cast_add_one hodd
  by_cases hb : b ≠ -1
  · rw [phiCoords_of_snd_ne_neg_one hb]
    by_cases hval : (a + b).val = halfTurn m
    · rw [normalRowNextA_of_val_eq hval]
      have hs : a + b = (halfTurn m : ZMod m) := by
        rw [← hval, ZMod.natCast_zmod_val]
      have hsum : a + (b + 1) = ((halfTurn m + 1 : ℕ) : ZMod m) := by
        push_cast; linear_combination hs
      rw [hsum]
      exact natCast_ne_zero_of_pos_lt' (by omega) (by omega)
    · rw [normalRowNextA_of_val_ne hval]
      intro h0
      apply hval
      have hs : a + b = (halfTurn m : ZMod m) := by
        linear_combination h0 - hh_cast
      rw [hs, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · push Not at hb
    subst hb
    by_cases ha : a = 0
    · subst ha
      rw [phiCoords_zero_neg_one, add_zero]
      simpa using natCast_ne_zero_of_pos_lt' (m := m) (k := 1) (by omega) (by omega)
    · rw [phiCoords_of_snd_eq_neg_one_ne_zero ha, add_zero]
      exact ha

/-- The first-return map $\Phi : \Sigma \to \Sigma$ for odd $m \ge 5$ (`d5_odd.tex:393-434`). -/
def firstReturnPhi (m : ℕ) (hodd : Odd m) (hm : 5 ≤ m) (w : SectionSigma m) : SectionSigma m :=
  let p := phiCoords m (w.1.1 1, w.1.1 2)
  ⟨sectionPoint m p.1 p.2,
    (inSectionSigma_sectionPoint_iff p.1 p.2).mpr
      (phiCoords_sum_ne_zero hodd hm (eq_sectionPoint_of_inSectionSigma w.2).2)⟩

theorem firstReturnPhi_sectionPoint (m : ℕ) (hodd : Odd m) (hm : 5 ≤ m)
    (a b : ZMod m) (hab : a + b ≠ 0) :
    (firstReturnPhi m hodd hm
      ⟨sectionPoint m a b, (inSectionSigma_sectionPoint_iff a b).mpr hab⟩).1 =
      sectionPoint m (phiCoords m (a, b)).1 (phiCoords m (a, b)).2 := by
  simp [firstReturnPhi]

/-- The first-return time $\ell : \Sigma \to \mathbb{N}$ (`d5_odd.tex:393-434`). -/
def firstReturnTime (m : ℕ) (w : SectionSigma m) : ℕ :=
  returnTimeCoords m (w.1.1 1, w.1.1 2)

theorem firstReturnTime_sectionPoint (m : ℕ) (a b : ZMod m) (hab : a + b ≠ 0) :
    firstReturnTime m ⟨sectionPoint m a b, (inSectionSigma_sectionPoint_iff a b).mpr hab⟩ =
      returnTimeCoords m (a, b) := by
  simp [firstReturnTime]

/-- Lemma `lem:firstreturn` (`d5_odd.tex:396-434`): for every odd $m \ge 5$ and every
$w \in \Sigma$, `firstReturnPhi` and `firstReturnTime` give the exact first return of $w$ to
$\Sigma$ under the normalized return map $G$. -/
theorem first_return_table (m : ℕ) (hodd : Odd m) (hm : 5 ≤ m) (w : SectionSigma m) :
    IsFirstReturnToSigma w.1 (firstReturnPhi m hodd hm w).1 (firstReturnTime m w) := by
  obtain ⟨hw_eq, hab⟩ := eq_sectionPoint_of_inSectionSigma w.2
  have hphi : (firstReturnPhi m hodd hm w).1 =
      sectionPoint m (phiCoords m (w.1.1 1, w.1.1 2)).1
        (phiCoords m (w.1.1 1, w.1.1 2)).2 := rfl
  have htime : firstReturnTime m w = returnTimeCoords m (w.1.1 1, w.1.1 2) := rfl
  rw [hw_eq, hphi, htime]
  generalize w.1.1 1 = a at hab ⊢
  generalize w.1.1 2 = b at hab ⊢
  by_cases hb : b ≠ -1
  · rw [phiCoords_of_snd_ne_neg_one hb, returnTimeCoords_of_snd_ne_neg_one hb]
    exact normal_row_first_return m hodd hm a b hb hab
  · push Not at hb
    subst hb
    by_cases ha : a = 0
    · subst ha
      rw [phiCoords_zero_neg_one, returnTimeCoords_zero_neg_one]
      exact long_wrap_first_return m hm
    · rw [phiCoords_of_snd_eq_neg_one_ne_zero ha, returnTimeCoords_of_snd_eq_neg_one_ne_zero ha]
      have ha1 : a ≠ 1 := fun h ↦ hab (by rw [h]; ring)
      exact short_last_row_first_return m hm a ha ha1

/-! ### Section 8: Lemma `lem:PhiCycle` — The Induced Map $\Phi$ Is One Cycle -/

private theorem two_mul_halfTurn_add_one_zmod {m : ℕ} (hodd : Odd m) :
    (2 : ZMod m) * ((halfTurn m : ZMod m) + 1) = 1 := by
  have hh := two_mul_halfTurn_cast_add_one hodd
  linear_combination hh

private theorem phiCoords_snd_step {m : ℕ} (p : ZMod m × ZMod m) :
    (phiCoords m p).2 = p.2 + 1 := by
  by_cases hb : p.2 ≠ -1
  · rw [phiCoords_of_snd_ne_neg_one hb]
  · push Not at hb
    by_cases ha : p.1 = 0
    · have hp : p = (0, -1) := Prod.ext ha hb
      rw [hp, phiCoords_zero_neg_one]; ring
    · have hp : p = (p.1, -1) := Prod.ext rfl hb
      rw [hp, phiCoords_of_snd_eq_neg_one_ne_zero ha]; ring

private theorem iterate_phiCoords_snd {m : ℕ} (k : ℕ) (p : ZMod m × ZMod m) :
    ((phiCoords m)^[k] p).2 = p.2 + (k : ZMod m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', phiCoords_snd_step, ih, Nat.cast_add, Nat.cast_one,
      add_assoc]

private theorem iterate_phiCoords_normal_run {m : ℕ} (hodd : Odd m) (hm : 5 ≤ m) :
    ∀ (r : ℕ) (k₀ b₀ : ℕ), 1 ≤ k₀ → k₀ + r ≤ m - 1 → b₀ + r ≤ m - 1 →
      ((phiCoords m)^[r]) (((k₀ : ZMod m) * ((halfTurn m : ZMod m) + 1) - (b₀ : ZMod m)),
        (b₀ : ZMod m)) =
      (((k₀ + r : ℕ) : ZMod m) * ((halfTurn m : ZMod m) + 1) - ((b₀ + r : ℕ) : ZMod m),
        ((b₀ + r : ℕ) : ZMod m))
  | 0, k₀, b₀, _, _, _ => by simp
  | r + 1, k₀, b₀, hk₀, hkr, hbr => by
    have : NeZero m := ⟨by omega⟩
    have hm_eq : 2 * halfTurn m + 1 = m := two_mul_halfTurn_add_one hodd
    have h2 : (2 : ZMod m) * ((halfTurn m : ZMod m) + 1) = 1 := two_mul_halfTurn_add_one_zmod hodd
    have hh_cast : 2 * (halfTurn m : ZMod m) + 1 = 0 := two_mul_halfTurn_cast_add_one hodd
    rw [Function.iterate_succ_apply',
      iterate_phiCoords_normal_run hodd hm r k₀ b₀ hk₀ (by omega) (by omega)]
    have hb_ne : (((b₀ + r : ℕ) : ZMod m)) ≠ -1 := by
      intro h
      have h0 : ((b₀ + r + 1 : ℕ) : ZMod m) = 0 := by
        rw [Nat.cast_add, Nat.cast_one, h]; ring
      exact natCast_ne_zero_of_pos_lt' (m := m) (k := b₀ + r + 1) (by omega) (by omega) h0
    rw [phiCoords_of_snd_ne_neg_one hb_ne]
    have hs_ne_h :
        ((((k₀ + r : ℕ) : ZMod m) * ((halfTurn m : ZMod m) + 1) - ((b₀ + r : ℕ) : ZMod m) +
          ((b₀ + r : ℕ) : ZMod m)).val) ≠ halfTurn m := by
      intro hval
      have hs_eq : ((k₀ + r : ℕ) : ZMod m) * ((halfTurn m : ZMod m) + 1) =
          (halfTurn m : ZMod m) := by
        have h1 : (((k₀ + r : ℕ) : ZMod m) * ((halfTurn m : ZMod m) + 1) -
            ((b₀ + r : ℕ) : ZMod m) + ((b₀ + r : ℕ) : ZMod m)) =
            ((k₀ + r : ℕ) : ZMod m) * ((halfTurn m : ZMod m) + 1) := by ring
        rw [← h1, ← ZMod.natCast_zmod_val (_ + _), hval]
      have hmul : ((k₀ + r : ℕ) : ZMod m) = -1 := by
        have h2s := congrArg (fun x : ZMod m ↦ 2 * x) hs_eq
        linear_combination h2s - ((k₀ + r : ℕ) : ZMod m) * h2 + hh_cast
      have h0 : ((k₀ + r + 1 : ℕ) : ZMod m) = 0 := by
        rw [Nat.cast_add, Nat.cast_one, hmul]; ring
      exact natCast_ne_zero_of_pos_lt' (m := m) (k := k₀ + r + 1) (by omega) (by omega) h0
    rw [normalRowNextA_of_val_ne hs_ne_h]
    apply Prod.ext
    · push_cast; ring
    · push_cast; ring

private theorem phiCoords_iter_m_from_row_zero {m : ℕ} (hodd : Odd m) (hm : 5 ≤ m)
    (a : ZMod m) (ha : a ≠ 0) :
    ((phiCoords m)^[m]) (a, 0) = (if a + 1 = 0 then (1 : ZMod m) else a + 1, 0) := by
  have : NeZero m := ⟨by omega⟩
  have hm_eq : 2 * halfTurn m + 1 = m := two_mul_halfTurn_add_one hodd
  have h2 : (2 : ZMod m) * ((halfTurn m : ZMod m) + 1) = 1 := two_mul_halfTurn_add_one_zmod hodd
  have hh_cast : 2 * (halfTurn m : ZMod m) + 1 = 0 := two_mul_halfTurn_cast_add_one hodd
  let k₀ : ℕ := (2 * a).val
  have hk₀_lt : k₀ < m := ZMod.val_lt (2 * a)
  have hk₀_cast : (k₀ : ZMod m) = 2 * a := ZMod.natCast_zmod_val (2 * a)
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h
    have h0 : k₀ = 0 := by omega
    have h2a : (2 : ZMod m) * a = 0 := by rw [← hk₀_cast, h0, Nat.cast_zero]
    apply ha
    linear_combination ((halfTurn m : ZMod m) + 1) * h2a - a * h2
  have ha_eq : a = (k₀ : ZMod m) * ((halfTurn m : ZMod m) + 1) := by
    linear_combination -((halfTurn m : ZMod m) + 1) * hk₀_cast - a * h2
  -- Phase 1: `m - 1 - k₀` normal-row steps from `(a, 0)` to `s = h` at row `m - 1 - k₀`.
  have h1 := iterate_phiCoords_normal_run hodd hm (m - 1 - k₀) k₀ 0 hk₀_pos (by omega) (by omega)
  have h1' : ((phiCoords m)^[m - 1 - k₀]) (a, 0) =
      ((halfTurn m : ZMod m) - ((m - 1 - k₀ : ℕ) : ZMod m), ((m - 1 - k₀ : ℕ) : ZMod m)) := by
    have hk_sum : k₀ + (m - 1 - k₀) = m - 1 := by omega
    have hm1_cast : ((m - 1 : ℕ) : ZMod m) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    have hs_h : ((m - 1 : ℕ) : ZMod m) * ((halfTurn m : ZMod m) + 1) = (halfTurn m : ZMod m) := by
      rw [hm1_cast]; linear_combination -hh_cast
    simpa [ha_eq, hk_sum, hs_h] using h1
  -- Phase 2: 1 step at `s = h`, row `b = m - 1 - k₀ ≤ m - 2`.
  have hb_ne : ((m - 1 - k₀ : ℕ) : ZMod m) ≠ -1 := by
    intro h
    have h0 : ((m - k₀ : ℕ) : ZMod m) = 0 := by
      have : m - k₀ = (m - 1 - k₀) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one, h]; ring
    exact natCast_ne_zero_of_pos_lt' (m := m) (k := m - k₀) (by omega) (by omega) h0
  have h2_step :
      phiCoords m ((halfTurn m : ZMod m) - ((m - 1 - k₀ : ℕ) : ZMod m),
        ((m - 1 - k₀ : ℕ) : ZMod m)) =
      (((1 : ℕ) : ZMod m) * ((halfTurn m : ZMod m) + 1) - ((m - k₀ : ℕ) : ZMod m),
        ((m - k₀ : ℕ) : ZMod m)) := by
    rw [phiCoords_of_snd_ne_neg_one hb_ne]
    have hval : ((halfTurn m : ZMod m) - ((m - 1 - k₀ : ℕ) : ZMod m) +
        ((m - 1 - k₀ : ℕ) : ZMod m)).val = halfTurn m := by
      have : (halfTurn m : ZMod m) - ((m - 1 - k₀ : ℕ) : ZMod m) +
          ((m - 1 - k₀ : ℕ) : ZMod m) = (halfTurn m : ZMod m) := by ring
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [normalRowNextA_of_val_eq hval]
    have hmk : ((m - k₀ : ℕ) : ZMod m) = ((m - 1 - k₀ : ℕ) : ZMod m) + 1 := by
      have : m - k₀ = (m - 1 - k₀) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    apply Prod.ext
    · rw [hmk]; push_cast; ring
    · rw [hmk]
  -- Phase 3: `k₀ - 1` normal-row steps reaching row `m - 1`.
  have h3 := iterate_phiCoords_normal_run hodd hm (k₀ - 1) 1 (m - k₀) le_rfl (by omega) (by omega)
  have h3' : ((phiCoords m)^[k₀ - 1])
      (((1 : ℕ) : ZMod m) * ((halfTurn m : ZMod m) + 1) - ((m - k₀ : ℕ) : ZMod m),
        ((m - k₀ : ℕ) : ZMod m)) = (a + 1, -1) := by
    have hk1 : 1 + (k₀ - 1) = k₀ := by omega
    have hb1 : (m - k₀) + (k₀ - 1) = m - 1 := by omega
    have hm1_cast : ((m - 1 : ℕ) : ZMod m) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hk1, hb1, hm1_cast] at h3
    rw [h3]
    apply Prod.ext
    · rw [← ha_eq]; ring
    · rfl
  -- Combine Phases 1–3 to get `m - 1` steps: `(a, 0) ↦ (a + 1, -1)`.
  have hm_sub1 : ((phiCoords m)^[m - 1]) (a, 0) = (a + 1, -1) := by
    have hsplit : m - 1 = (k₀ - 1) + (1 + (m - 1 - k₀)) := by omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
      h1', h2_step, h3']
  -- Phase 4: last-row step at `b = -1`.
  rw [show ((phiCoords m)^[m]) (a, 0) = ((phiCoords m)^[1 + (m - 1)]) (a, 0) by
    congr 1; omega]
  rw [Function.iterate_add_apply, Function.iterate_one, hm_sub1]
  by_cases ha1 : a + 1 = 0
  · simp [ha1, phiCoords_zero_neg_one]
  · simp [ha1, phiCoords_of_snd_eq_neg_one_ne_zero ha1]

private theorem sectionEquiv_symm_firstReturnPhi {m : ℕ} (hodd : Odd m) (hm : 5 ≤ m)
    (w : SectionSigma m) :
    ((sectionEquiv m).symm (firstReturnPhi m hodd hm w)).1 =
      phiCoords m ((sectionEquiv m).symm w).1 := by
  simp [firstReturnPhi]

private theorem iterate_firstReturnPhi_coords {m : ℕ} (hodd : Odd m) (hm : 5 ≤ m)
    (k : ℕ) (w : SectionSigma m) :
    ((sectionEquiv m).symm ((firstReturnPhi m hodd hm)^[k] w)).1 =
      (phiCoords m)^[k] ((sectionEquiv m).symm w).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      sectionEquiv_symm_firstReturnPhi, ih]

private theorem iterate_phiCoords_mul_m {m : ℕ} (hodd : Odd m) (hm : 5 ≤ m) :
    ∀ q : ℕ, q < m - 1 →
      ((phiCoords m)^[q * m]) (1, 0) = (((q + 1 : ℕ) : ZMod m), 0)
  | 0, _ => by simp
  | q + 1, hq => by
    have hprev := iterate_phiCoords_mul_m hodd hm q (by omega)
    have hsplit : (q + 1) * m = m + q * m := by ring
    rw [hsplit, Function.iterate_add_apply, hprev]
    have hq1_ne : ((q + 1 : ℕ) : ZMod m) ≠ 0 :=
      natCast_ne_zero_of_pos_lt' (by omega) (by omega)
    rw [phiCoords_iter_m_from_row_zero hodd hm _ hq1_ne]
    have hq2_ne : ((q + 1 : ℕ) : ZMod m) + 1 ≠ 0 := by
      rw [show ((q + 1 : ℕ) : ZMod m) + 1 = ((q + 2 : ℕ) : ZMod m) by push_cast; ring]
      exact natCast_ne_zero_of_pos_lt' (by omega) (by omega)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq2_ne]
    apply Prod.ext
    · push_cast; ring
    · rfl

private theorem iterate_phiCoords_full_period {m : ℕ} (hodd : Odd m) (hm : 5 ≤ m) :
    ((phiCoords m)^[(m - 1) * m]) (1, 0) = (1, 0) := by
  have hprev := iterate_phiCoords_mul_m hodd hm (m - 2) (by omega)
  have hsplit : (m - 1) * m = m + (m - 2) * m := by
    have : m - 1 = (m - 2) + 1 := by omega
    rw [this]; ring
  rw [hsplit, Function.iterate_add_apply, hprev]
  have h1 : m - 2 + 1 = m - 1 := by omega
  rw [h1]
  have hm1_ne : ((m - 1 : ℕ) : ZMod m) ≠ 0 :=
    natCast_ne_zero_of_pos_lt' (by omega) (by omega)
  rw [phiCoords_iter_m_from_row_zero hodd hm _ hm1_ne]
  have hm1_add : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
    ring
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1_add h]

/-- Lemma `lem:PhiCycle` (`d5_odd.tex:799-834`): for every odd $m \ge 5$, the first-return map
$\Phi$ is a single cycle of length $m(m - 1)$ on $\Sigma$. -/
theorem firstReturnPhi_isSingleCycle (m : ℕ) [NeZero m] (hodd : Odd m) (hm : 5 ≤ m) :
    IsSingleCycle (firstReturnPhi m hodd hm) := by
  have h1_ne : (1 : ZMod m) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_lt' (m := m) (k := 1) (by omega) (by omega)
  have hcard : Fintype.card (SectionSigma m) = m * (m - 1) := card_sectionSigma m
  have hN_pos : 0 < Fintype.card (SectionSigma m) := by
    rw [hcard]; exact Nat.mul_pos (by omega) (by omega)
  have : NeZero (Fintype.card (SectionSigma m)) := ⟨by omega⟩
  set N := Fintype.card (SectionSigma m)
  set Φ := firstReturnPhi m hodd hm
  let x₀ : SectionSigma m :=
    ⟨sectionPoint m 1 0, (inSectionSigma_sectionPoint_iff 1 0).mpr (by simpa using h1_ne)⟩
  have hx₀_coords : ((sectionEquiv m).symm x₀).1 = (1, 0) := by
    simp [x₀]
  have hper : Φ^[N] x₀ = x₀ := by
    apply (sectionEquiv m).symm.injective
    apply Subtype.ext
    rw [iterate_firstReturnPhi_coords, hx₀_coords, hcard, mul_comm]
    exact iterate_phiCoords_full_period hodd hm
  let f : ZMod N → SectionSigma m := fun r ↦ Φ^[r.val] x₀
  have hN_gt1 : 1 < N := by
    rw [show N = m * (m - 1) from hcard]
    have : 5 * 4 ≤ m * (m - 1) := Nat.mul_le_mul hm (by omega)
    omega
  have hf_step : ∀ r : ZMod N, Φ (f r) = f (r + 1) := by
    intro r
    change Φ (Φ^[r.val] x₀) = Φ^[(r + 1).val] x₀
    rw [← Function.iterate_succ_apply' Φ r.val x₀, Nat.succ_eq_add_one]
    have hr_lt : r.val < N := ZMod.val_lt r
    by_cases hlast : r.val + 1 < N
    · have hval : (r + 1).val = r.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN_gt1,
          Nat.mod_eq_of_lt hlast]
      rw [hval]
    · have hEq : r.val + 1 = N := by omega
      have hval : (r + 1).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN_gt1,
          hEq, Nat.mod_self]
      rw [hEq, hval, Function.iterate_zero_apply, hper]
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ hEq
    have hr₁_lt : r₁.val < m * (m - 1) := hcard ▸ ZMod.val_lt r₁
    have hr₂_lt : r₂.val < m * (m - 1) := hcard ▸ ZMod.val_lt r₂
    set q₁ := r₁.val / m
    set rem₁ := r₁.val % m
    set q₂ := r₂.val / m
    set rem₂ := r₂.val % m
    have hrem₁_lt : rem₁ < m := Nat.mod_lt _ (by omega)
    have hrem₂_lt : rem₂ < m := Nat.mod_lt _ (by omega)
    have hq₁_lt : q₁ < m - 1 := Nat.div_lt_of_lt_mul hr₁_lt
    have hq₂_lt : q₂ < m - 1 := Nat.div_lt_of_lt_mul hr₂_lt
    have hsnd : (rem₁ : ZMod m) = (rem₂ : ZMod m) := by
      have h1 := congrArg (fun w ↦ ((sectionEquiv m).symm w).1.2) hEq
      simp only [f, Φ, iterate_firstReturnPhi_coords, hx₀_coords, iterate_phiCoords_snd,
        zero_add] at h1
      have hdiv₁ : (r₁.val : ZMod m) = (rem₁ : ZMod m) := by
        rw [← Nat.div_add_mod r₁.val m, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, zero_add]
      have hdiv₂ : (r₂.val : ZMod m) = (rem₂ : ZMod m) := by
        rw [← Nat.div_add_mod r₂.val m, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, zero_add]
      rw [← hdiv₁, ← hdiv₂]
      exact h1
    have hrem_eq : rem₁ = rem₂ := by
      have h1 : rem₁ = (rem₁ : ZMod m).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrem₁_lt]
      have h2 : rem₂ = (rem₂ : ZMod m).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrem₂_lt]
      rw [h1, h2, hsnd]
    have hadv := congrArg (fun w ↦ ((sectionEquiv m).symm (Φ^[m - rem₁] w)).1) hEq
    simp only [f, Φ, ← Function.iterate_add_apply, iterate_firstReturnPhi_coords,
      hx₀_coords] at hadv
    have hadd₁ : m - rem₁ + r₁.val = (q₁ + 1) * m := by
      calc m - rem₁ + r₁.val = m - rem₁ + (m * q₁ + rem₁) := by rw [Nat.div_add_mod]
        _ = m * q₁ + (m - rem₁ + rem₁) := by ring
        _ = m * q₁ + m := by rw [Nat.sub_add_cancel (by omega)]
        _ = (q₁ + 1) * m := by ring
    have hadd₂ : m - rem₁ + r₂.val = (q₂ + 1) * m := by
      rw [hrem_eq]
      calc m - rem₂ + r₂.val = m - rem₂ + (m * q₂ + rem₂) := by rw [Nat.div_add_mod]
        _ = m * q₂ + (m - rem₂ + rem₂) := by ring
        _ = m * q₂ + m := by rw [Nat.sub_add_cancel (by omega)]
        _ = (q₂ + 1) * m := by ring
    rw [hadd₁, hadd₂] at hadv
    have hrow0 : ∀ q : ℕ, q < m - 1 →
        ((phiCoords m)^[(q + 1) * m]) (1, 0) =
          (if q + 1 = m - 1 then (1 : ZMod m) else ((q + 2 : ℕ) : ZMod m), 0) := by
      intro q hq
      by_cases hlast : q + 1 = m - 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h, hlast]
        exact iterate_phiCoords_full_period hodd hm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast]
        have := iterate_phiCoords_mul_m hodd hm (q + 1) (by omega)
        simpa [add_assoc] using this
    rw [hrow0 q₁ hq₁_lt, hrow0 q₂ hq₂_lt] at hadv
    have hfst := congrArg Prod.fst hadv
    dsimp only at hfst
    have hq_eq : q₁ = q₂ := by
      have h1_ne_q : ∀ q : ℕ, q < m - 1 → q + 1 ≠ m - 1 →
          (1 : ZMod m) ≠ ((q + 2 : ℕ) : ZMod m) := by
        intro q hq1 hq2 h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < m),
          ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      split_ifs at hfst with h1 h2
      · omega
      · exact absurd hfst (h1_ne_q q₂ hq₂_lt h2)
      · exact absurd hfst.symm (h1_ne_q q₁ hq₁_lt h1)
      · have hval := congrArg ZMod.val hfst
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
        omega
    have hr_val_eq : r₁.val = r₂.val := by
      rw [← Nat.div_add_mod r₁.val m, ← Nat.div_add_mod r₂.val m]
      exact congrArg₂ (fun a b ↦ m * a + b) hq_eq hrem_eq
    rw [← ZMod.natCast_zmod_val r₁, ← ZMod.natCast_zmod_val r₂, hr_val_eq]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [ZMod.card]⟩
  rw [isSingleCycle_iff]
  exact ⟨inferInstance, Equiv.ofBijective f hf_bij, hf_step⟩

/-! ### Section 8: Lemma `lem:total` — Total Excursion Length -/

private theorem normal_row_sum_eq (m : ℕ) [NeZero m] (hodd : Odd m) (hm : 5 ≤ m) (b : ZMod m) :
    ∑ a ∈ (Finset.univ : Finset (ZMod m)).erase (-b), normalRowReturnTime m a b = m ^ 3 := by
  set h := halfTurn m
  have hm_eq : 2 * h + 1 = m := two_mul_halfTurn_add_one hodd
  have hh_ge2 : 2 ≤ h := two_le_halfTurn hm
  have hreindex :
      ∑ a ∈ (Finset.univ : Finset (ZMod m)).erase (-b), normalRowReturnTime m a b =
        ∑ s ∈ (Finset.univ : Finset (ZMod m)).erase 0,
          (if s.val < h then (h + 1) * m
           else if s.val = h then 2 * (h + 1) * m
           else (3 * h + 2) * m) := by
    refine Finset.sum_bij (fun a _ ↦ a + b) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_erase] at ha ⊢
      exact ⟨fun h0 ↦ ha.1 (eq_neg_of_add_eq_zero_left h0), Finset.mem_univ _⟩
    · intro a₁ _ a₂ _ hEq
      exact add_right_cancel hEq
    · intro s hs
      rw [Finset.mem_erase] at hs
      refine ⟨s - b, Finset.mem_erase.mpr ⟨fun h0 ↦ hs.1 (by linear_combination h0),
        Finset.mem_univ _⟩, sub_add_cancel s b⟩
    · intro a _
      by_cases hlt : (a + b).val < h
      · rw [normalRowReturnTime_of_lt hlt, ite_eq_left_iff.mpr fun hc ↦ absurd hlt hc]
      · by_cases heq : (a + b).val = h
        · rw [normalRowReturnTime_of_eq heq, ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt,
            ite_eq_left_iff.mpr fun hc ↦ absurd heq hc]
        · have hgt : h < (a + b).val := by omega
          rw [normalRowReturnTime_of_gt hgt, ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc heq]
  rw [hreindex]
  have hIco :
      ∑ s ∈ (Finset.univ : Finset (ZMod m)).erase 0,
          (if s.val < h then (h + 1) * m
           else if s.val = h then 2 * (h + 1) * m
           else (3 * h + 2) * m) =
        ∑ k ∈ Finset.Ico 1 m,
          (if k < h then (h + 1) * m
           else if k = h then 2 * (h + 1) * m
           else (3 * h + 2) * m) := by
    refine Finset.sum_bij (fun s _ ↦ s.val) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_erase] at hs
      rw [Finset.mem_Ico]
      have hpos : 0 < s.val := by
        by_contra h0
        have : s.val = 0 := by omega
        exact hs.1 (by rw [← ZMod.natCast_zmod_val s, this, Nat.cast_zero])
      exact ⟨hpos, ZMod.val_lt s⟩
    · intro s₁ _ s₂ _ hEq
      rw [← ZMod.natCast_zmod_val s₁, ← ZMod.natCast_zmod_val s₂, hEq]
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨(k : ZMod m), Finset.mem_erase.mpr
        ⟨natCast_ne_zero_of_pos_lt' (by omega) hk.2, Finset.mem_univ _⟩,
        by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk.2]⟩
    · intro _ _; rfl
  rw [hIco]
  have hsplit1 : Finset.Ico 1 m = Finset.Ico 1 h ∪ Finset.Ico h m :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hdisj1 : Disjoint (Finset.Ico 1 h) (Finset.Ico h m) :=
    Finset.Ico_disjoint_Ico_consecutive 1 h m
  have hsplit2 : Finset.Ico h m = insert h (Finset.Ico (h + 1) m) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotmem : h ∉ Finset.Ico (h + 1) m := by simp
  rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_insert hnotmem]
  have hs1 : ∑ k ∈ Finset.Ico 1 h,
      (if k < h then (h + 1) * m else if k = h then 2 * (h + 1) * m else (3 * h + 2) * m) =
      (h - 1) * ((h + 1) * m) := by
    rw [Finset.sum_congr rfl (fun k hk ↦
      ite_eq_left_iff.mpr fun hc ↦ absurd (Finset.mem_Ico.mp hk).2 hc)]
    simp [Nat.card_Ico]
  have hs2 :
      (if h < h then (h + 1) * m else if h = h then 2 * (h + 1) * m else (3 * h + 2) * m) =
      2 * (h + 1) * m := by
    simp
  have hs3 : ∑ k ∈ Finset.Ico (h + 1) m,
      (if k < h then (h + 1) * m else if k = h then 2 * (h + 1) * m else (3 * h + 2) * m) =
      h * ((3 * h + 2) * m) := by
    rw [Finset.sum_congr rfl (fun k hk ↦ by
      have hk1 := (Finset.mem_Ico.mp hk).1
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)])]
    simp [Nat.card_Ico, show m - (h + 1) = h by omega]
  rw [hs1, hs2, hs3]
  zify [show 1 ≤ h by omega]
  rw [show (m : ℤ) = 2 * (h : ℤ) + 1 by exact_mod_cast hm_eq.symm]
  ring

/-- Lemma `lem:total` (`d5_odd.tex:836-858`): for every odd $m \ge 5$, the sum of all
first-return excursion lengths over $\Sigma$ equals $m^4$. -/
theorem sum_firstReturnTime (m : ℕ) [NeZero m] (hodd : Odd m) (hm : 5 ≤ m) :
    ∑ w : SectionSigma m, firstReturnTime m w = m ^ 4 := by
  rw [← Equiv.sum_comp (sectionEquiv m)]
  have hsigma :
      ∑ p : SigmaCoords m, firstReturnTime m (sectionEquiv m p) =
        ∑ b : ZMod m, ∑ a ∈ (Finset.univ : Finset (ZMod m)).erase (-b),
          returnTimeCoords m (a, b) := by
    rw [Finset.sum_sigma' (Finset.univ : Finset (ZMod m))
      (fun b ↦ (Finset.univ : Finset (ZMod m)).erase (-b))
      (fun b a ↦ returnTimeCoords m (a, b))]
    refine Finset.sum_bij (fun p _ ↦ (⟨p.1.2, p.1.1⟩ : Σ _ : ZMod m, ZMod m)) ?_ ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_sigma, Finset.mem_erase]
      refine ⟨Finset.mem_univ _, ⟨fun h0 ↦ p.2 (by dsimp only at h0; rw [h0, neg_add_cancel]),
        Finset.mem_univ _⟩⟩
    · intro p₁ _ p₂ _ hEq
      apply Subtype.ext
      have h1 : p₁.1.2 = p₂.1.2 := congrArg Sigma.fst hEq
      have h2 : p₁.1.1 = p₂.1.1 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      exact Prod.ext h2 h1
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_erase] at hx
      refine ⟨⟨(x.2, x.1), fun h0 ↦ hx.2.1 (eq_neg_of_add_eq_zero_left h0)⟩,
        Finset.mem_univ _, rfl⟩
    · intro p _; simp [firstReturnTime]
  rw [hsigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ (-1 : ZMod m))]
  have hnorm :
      ∑ b ∈ (Finset.univ : Finset (ZMod m)).erase (-1 : ZMod m),
          ∑ a ∈ (Finset.univ : Finset (ZMod m)).erase (-b), returnTimeCoords m (a, b) =
        (m - 1) * m ^ 3 := by
    have hrow : ∀ b ∈ (Finset.univ : Finset (ZMod m)).erase (-1 : ZMod m),
        ∑ a ∈ (Finset.univ : Finset (ZMod m)).erase (-b), returnTimeCoords m (a, b) = m ^ 3 := by
      intro b hb
      have hb_ne : b ≠ -1 := (Finset.mem_erase.mp hb).1
      rw [Finset.sum_congr rfl (fun a _ ↦ returnTimeCoords_of_snd_ne_neg_one hb_ne)]
      exact normal_row_sum_eq m hodd hm b
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, smul_eq_mul]
  have hlast :
      ∑ a ∈ (Finset.univ : Finset (ZMod m)).erase (-(-1 : ZMod m)),
          returnTimeCoords m (a, -1) = m ^ 3 := by
    rw [neg_neg]
    have h0_mem : (0 : ZMod m) ∈ (Finset.univ : Finset (ZMod m)).erase (1 : ZMod m) :=
      Finset.mem_erase.mpr ⟨(by
        simpa using (natCast_ne_zero_of_pos_lt' (m := m) (k := 1) (by omega) (by omega)).symm),
        Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, returnTimeCoords_zero_neg_one]
    have hrest :
        ∑ a ∈ ((Finset.univ : Finset (ZMod m)).erase 1).erase 0, returnTimeCoords m (a, -1) =
          (m - 2) * (m - 1) := by
      rw [Finset.sum_congr rfl (fun a ha ↦
        returnTimeCoords_of_snd_eq_neg_one_ne_zero (Finset.mem_erase.mp ha).1)]
      rw [Finset.sum_const, Finset.card_erase_of_mem h0_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, smul_eq_mul,
        show m - 1 - 1 = m - 2 by omega]
    rw [hrest, mul_comm (m - 2) (m - 1)]
    have hle : (m - 1) * (m - 2) ≤ m ^ 3 := by
      calc (m - 1) * (m - 2) ≤ m * m := Nat.mul_le_mul (Nat.sub_le m 1) (Nat.sub_le m 2)
        _ ≤ m * m * m := Nat.le_mul_of_pos_right _ (by omega)
        _ = m ^ 3 := by ring
    exact Nat.sub_add_cancel hle
  rw [hlast, hnorm]
  calc m ^ 3 + (m - 1) * m ^ 3 = (1 + (m - 1)) * m ^ 3 := by ring
    _ = m * m ^ 3 := by rw [show 1 + (m - 1) = m by omega]
    _ = m ^ 4 := by ring

/-! ### Section 8: Lemma `lem:splice` (Induced-Map Splice Lemma) & Lemma `lem:cycle` -/

private theorem exists_unique_interval {K : ℕ} (T : ℕ → ℕ) (h0 : T 0 = 0)
    (hmono : ∀ j < K, T j < T (j + 1)) {d : ℕ} (hd : d < T K) :
    ∃ j < K, T j ≤ d ∧ d < T (j + 1) := by
  induction K with
  | zero => rw [h0] at hd; omega
  | succ K ih =>
    by_cases hlt : d < T K
    · obtain ⟨j, hj, hle, hjlt⟩ := ih (fun i hi ↦ hmono i (by omega)) hlt
      exact ⟨j, by omega, hle, hjlt⟩
    · exact ⟨K, by omega, by omega, hd⟩

/-- Lemma `lem:splice` (`d5_odd.tex:860-873`): if $F$ is a bijection of a finite set $X$,
every point of a subset $\Sigma \subseteq X$ has a positive first return to $\Sigma$, the
first-return map $\Phi$ is a single cycle on $\Sigma$, and the sum of all first-return times
equals $|X|$, then $F$ is a single cycle on $X$. -/
theorem induced_map_splice {X : Type*} [Fintype X] (F : X → X)
    (S : X → Prop) [DecidablePred S]
    (Φ : {x // S x} → {x // S x}) (ℓ : {x // S x} → ℕ)
    (hbij : Function.Bijective F)
    (hret : ∀ x : {x // S x},
      0 < ℓ x ∧ F^[ℓ x] x.1 = (Φ x).1 ∧ ∀ t : ℕ, 0 < t → t < ℓ x → ¬ S (F^[t] x.1))
    (hPhi : IsSingleCycle Φ)
    (hsum : ∑ x : {x // S x}, ℓ x = Fintype.card X) :
    IsSingleCycle F := by
  rw [isSingleCycle_iff] at hPhi ⊢
  set K := Fintype.card {x // S x}
  set N := Fintype.card X
  obtain ⟨hK_nz, e, he⟩ := hPhi
  have hK_pos : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  let T : ℕ → ℕ := Nat.rec 0 (fun j acc ↦ acc + ℓ (e (j : ZMod K)))
  have hT_zero : T 0 = 0 := rfl
  have hT_succ : ∀ j, T (j + 1) = T j + ℓ (e (j : ZMod K)) := fun _ ↦ rfl
  have hT_eq_sum : ∀ n, T n = ∑ j ∈ Finset.range n, ℓ (e (j : ZMod K)) := by
    intro n
    induction n with
    | zero => simp [hT_zero]
    | succ n ih => rw [hT_succ, ih, Finset.sum_range_succ]
  have hT_K : T K = N := by
    rw [hT_eq_sum, ← hsum, ← Equiv.sum_comp e]
    refine Finset.sum_bij (fun j _ ↦ (j : ZMod K)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 := congrArg ZMod.val hEq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj₁),
        ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj₂)] at h1
      exact h1
    · intro r _
      exact ⟨r.val, Finset.mem_range.mpr (ZMod.val_lt r), ZMod.natCast_zmod_val r⟩
    · intro _ _; rfl
  have hT_mono : ∀ j < K, T j < T (j + 1) := fun j _ ↦ by
    rw [hT_succ]
    have := (hret (e (j : ZMod K))).1
    omega
  have hN_pos : 0 < N := by
    have h1 : 0 < T 1 := by simpa [hT_zero] using hT_mono 0 hK_pos
    have hle : T 1 ≤ T K := by
      have hmono_le : ∀ a b, a ≤ b → T a ≤ T b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact le_trans ih (Nat.le_add_right _ _)
      exact hmono_le 1 K hK_pos
    omega
  have : NeZero N := ⟨by omega⟩
  have hiter_T : ∀ j : ℕ, F^[T j] (e 0).1 = (e (j : ZMod K)).1 := by
    intro j
    induction j with
    | zero => simp [hT_zero]
    | succ j ih =>
      rw [hT_succ, add_comm, Function.iterate_add_apply, ih, (hret _).2.1, he,
        Nat.cast_add, Nat.cast_one]
  have hper : F^[N] (e 0).1 = (e 0).1 := by
    rw [← hT_K, hiter_T, ZMod.natCast_self]
  let g : ZMod N → X := fun r ↦ F^[r.val] (e 0).1
  have hg_step : ∀ r : ZMod N, F (g r) = g (r + 1) := by
    intro r
    change F (F^[r.val] (e 0).1) = F^[(r + 1).val] (e 0).1
    rw [← Function.iterate_succ_apply' F r.val (e 0).1, Nat.succ_eq_add_one]
    have hr_lt : r.val < N := ZMod.val_lt r
    by_cases hN1 : N = 1
    · have hr0 : r.val = 0 := by omega
      have hval : (r + 1).val = 0 := by
        have := ZMod.val_lt (r + 1); omega
      rw [hr0, hval, Function.iterate_zero_apply, show (0 + 1 : ℕ) = N by omega, hper]
    · by_cases hlast : r.val + 1 < N
      · have hval : (r + 1).val = r.val + 1 := by
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < N),
            Nat.mod_eq_of_lt hlast]
        rw [hval]
      · have hEq : r.val + 1 = N := by omega
        have hval : (r + 1).val = 0 := by
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < N),
            hEq, Nat.mod_self]
        rw [hEq, hval, Function.iterate_zero_apply, hper]
  have hg_inj : Function.Injective g := by
    have hno_short : ∀ d : ℕ, 0 < d → d < N → F^[d] (e 0).1 ≠ (e 0).1 := by
      intro d hd0 hdN hFd
      obtain ⟨j, hjK, hTle, hTlt⟩ := exists_unique_interval T hT_zero hT_mono (hT_K.symm ▸ hdN)
      set t := d - T j
      have hd_eq : t + T j = d := Nat.sub_add_cancel hTle
      have ht_lt : t < ℓ (e (j : ZMod K)) := by
        rw [hT_succ] at hTlt; omega
      have hFt : F^[t] (e (j : ZMod K)).1 = (e 0).1 := by
        rw [← hiter_T j, ← Function.iterate_add_apply, hd_eq, hFd]
      by_cases ht0 : 0 < t
      · exact (hret (e (j : ZMod K))).2.2 t ht0 ht_lt (hFt.symm ▸ (e 0).2)
      · have ht_zero : t = 0 := by omega
        rw [ht_zero, Function.iterate_zero_apply] at hFt
        have heq_e : e (j : ZMod K) = e 0 := Subtype.ext hFt
        have hj_zmod : (j : ZMod K) = 0 := e.injective heq_e
        have hj_zero : j = 0 := by
          have := congrArg ZMod.val hj_zmod
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjK, ZMod.val_zero] at this
          exact this
        rw [hj_zero, hT_zero, ht_zero] at hd_eq
        omega
    intro r₁ r₂ hEq
    have hlt1 : r₁.val < N := ZMod.val_lt r₁
    have hlt2 : r₂.val < N := ZMod.val_lt r₂
    have hval_eq : r₁.val = r₂.val := by
      rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
      · exfalso
        have hsplit : r₂.val = r₁.val + (r₂.val - r₁.val) := by omega
        have h1 : F^[r₁.val] (F^[r₂.val - r₁.val] (e 0).1) = F^[r₁.val] (e 0).1 := by
          rw [← Function.iterate_add_apply, ← hsplit]
          exact hEq.symm
        exact hno_short (r₂.val - r₁.val) (by omega) (by omega) (hbij.1.iterate r₁.val h1)
      · exact heq
      · exfalso
        have hsplit : r₁.val = r₂.val + (r₁.val - r₂.val) := by omega
        have h1 : F^[r₂.val] (F^[r₁.val - r₂.val] (e 0).1) = F^[r₂.val] (e 0).1 := by
          rw [← Function.iterate_add_apply, ← hsplit]
          exact hEq
        exact hno_short (r₁.val - r₂.val) (by omega) (by omega) (hbij.1.iterate r₂.val h1)
    rw [← ZMod.natCast_zmod_val r₁, ← ZMod.natCast_zmod_val r₂, hval_eq]
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [ZMod.card]⟩
  exact ⟨inferInstance, Equiv.ofBijective g hg_bij, hg_step⟩

/-- Lemma `lem:cycle` (`d5_odd.tex:875-884`): for every odd $m \ge 5$, the normalized return map
$G$ is a single $m^4$-cycle on $A_m$. -/
theorem cycle_lemma_ge5 (m : ℕ) [NeZero m] (hodd : Odd m) (hm : 5 ≤ m) :
    IsSingleCycle (normalizedReturnG m) := by
  exact induced_map_splice (normalizedReturnG m) inSectionSigma
    (firstReturnPhi m hodd hm) (firstReturnTime m)
    (bijective_normalizedReturnG m (by omega))
    (fun w ↦ by
      rcases (isFirstReturnToSigma_iff _ _ _).mp (first_return_table m hodd hm w) with
        ⟨hpos, heq, _, hint⟩
      exact ⟨hpos, heq, hint⟩)
    (firstReturnPhi_isSingleCycle m hodd hm)
    (by rw [sum_firstReturnTime m hodd hm, card_rootFlat])

/-! ### Sections 1 & 9: Hamilton Decomposition of $D_5(m)$ (`thm:main`, `thm:intro-main`) -/

/-- A digraph $H$ on a vertex type $V$ is a single directed Hamilton cycle if there is a cyclic
ordering $e : \mathbb{Z}_{|V|} \simeq V$ (with $|V| = \mathrm{Nat.card}\,V > 0$) whose consecutive
arcs are precisely the arcs of $H$ (`d5_odd.tex:59-66`). -/
def IsHamiltonCycleDigraph {V : Type*} (H : Digraph V) : Prop :=
  ∃ (_ : NeZero (Nat.card V)) (e : ZMod (Nat.card V) ≃ V),
    ∀ x y : V, H.Adj x y ↔ ∃ r : ZMod (Nat.card V), x = e r ∧ y = e (r + 1)

theorem isHamiltonCycleDigraph_iff {V : Type*} (H : Digraph V) :
    IsHamiltonCycleDigraph H ↔
      ∃ (_ : NeZero (Nat.card V)) (e : ZMod (Nat.card V) ≃ V),
        ∀ x y : V, H.Adj x y ↔ ∃ r : ZMod (Nat.card V), x = e r ∧ y = e (r + 1) := by rfl

private theorem zmodCast_add_one {a b : ℕ} (h : a = b) (r : ZMod a) :
    Equiv.cast (congrArg ZMod h) (r + 1) = Equiv.cast (congrArg ZMod h) r + 1 := by
  subst h
  rfl

/-- Every `IsHamiltonCycleDigraph` on a finite vertex type admits a directed Hamilton cycle in the
canonical `Digraph.HasDirectedHamiltonCycle` sense. -/
theorem IsHamiltonCycleDigraph.hasDirectedHamiltonCycle {V : Type*} [Fintype V] {H : Digraph V}
    (h : IsHamiltonCycleDigraph H) : H.HasDirectedHamiltonCycle := by
  obtain ⟨_, e, he⟩ := h
  have hcard : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  let castE : ZMod (Fintype.card V) ≃ ZMod (Nat.card V) := Equiv.cast (congrArg ZMod hcard.symm)
  have hcast_add : ∀ r : ZMod (Fintype.card V), castE (r + 1) = castE r + 1 :=
    zmodCast_add_one hcard.symm
  rw [Digraph.hasDirectedHamiltonCycle_iff]
  refine ⟨castE.trans e, fun r ↦ (he _ _).mpr ⟨castE r, rfl, ?_⟩⟩
  simp [Equiv.trans_apply, hcast_add]

/-- Every `IsHamiltonCycleDigraph` is a directed 1-factor whose underlying permutation is a single
cycle covering all vertices. -/
theorem IsHamiltonCycleDigraph.exists_oneFactor {V : Type*} {H : Digraph V}
    (h : IsHamiltonCycleDigraph H) :
    ∃ σ : Equiv.Perm V, H.IsOneFactor σ ∧ ∀ x y : V, H.Adj x y ↔ y = σ x := by
  obtain ⟨_, e, he⟩ := h
  let σ : Equiv.Perm V := e.symm.trans ((Equiv.addRight (1 : ZMod (Nat.card V))).trans e)
  refine ⟨σ, ?_, ?_⟩
  · intro x
    refine (he x (σ x)).mpr ⟨e.symm x, (e.apply_symm_apply x).symm, rfl⟩
  · intro x y
    rw [he]
    constructor
    · rintro ⟨r, rfl, rfl⟩
      simp [σ]
    · rintro rfl
      exact ⟨e.symm x, (e.apply_symm_apply x).symm, rfl⟩

/-- A directed Hamilton decomposition of a digraph $D$ indexed by $\iota$ is a family of
subdigraphs $H_c \le D$, each a single directed Hamilton cycle, whose arc sets partition the arc
set of $D$ (`d5_odd.tex:59-66, 905-928`). -/
def HasDirectedHamiltonDecomposition {V : Type*} {ι : Type*}
    (D : Digraph V) (H : ι → Digraph V) : Prop :=
  (∀ c, H c ≤ D) ∧
  (∀ c, IsHamiltonCycleDigraph (H c)) ∧
  Set.Pairwise Set.univ
    (fun c₁ c₂ ↦ Disjoint {e : V × V | (H c₁).Adj e.1 e.2} {e : V × V | (H c₂).Adj e.1 e.2}) ∧
  (⋃ c, {e : V × V | (H c).Adj e.1 e.2}) = {e : V × V | D.Adj e.1 e.2}

theorem hasDirectedHamiltonDecomposition_iff {V : Type*} {ι : Type*}
    (D : Digraph V) (H : ι → Digraph V) :
    HasDirectedHamiltonDecomposition D H ↔
      (∀ c, H c ≤ D) ∧
      (∀ c, IsHamiltonCycleDigraph (H c)) ∧
      Set.Pairwise Set.univ
        (fun c₁ c₂ ↦ Disjoint {e : V × V | (H c₁).Adj e.1 e.2} {e : V × V | (H c₂).Adj e.1 e.2}) ∧
      (⋃ c, {e : V × V | (H c).Adj e.1 e.2}) = {e : V × V | D.Adj e.1 e.2} := by rfl

/-- For every $m \ge 2$, the five color arc sets `colorArcSet m c` ($c \in \mathbb{Z}_5$)
partition the directed arc set of $D_5(m)$ (`d5_odd.tex:203-206, 926-927`). -/
theorem colorArcSet_partition (m : ℕ) (hm : 2 ≤ m) :
    Set.Pairwise Set.univ
      (fun c₁ c₂ : ZMod 5 ↦ Disjoint (colorArcSet m c₁) (colorArcSet m c₂)) ∧
    (⋃ c : ZMod 5, colorArcSet m c) =
      {e : Vertex m × Vertex m | (directedTorus5 m).Adj e.1 e.2} := by
  have h1_ne : (1 : ZMod m) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_lt' (m := m) (k := 1) (by omega) (by omega)
  have hstd_inj : Function.Injective (stdBasis m) := by
    intro i j hEq
    by_contra hne
    have hval := congrFun hEq i
    rw [stdBasis_apply_self, stdBasis_apply_of_ne m hne] at hval
    exact h1_ne hval
  refine ⟨?_, ?_⟩
  · intro c₁ _ c₂ _ hne
    rw [Set.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    rw [mem_colorArcSet_iff, torusColorStep_apply] at h1 h2
    have hstd : stdBasis m (directionSchedule (sigmaSum m x) (iotaRootFlat m x) c₁) =
        stdBasis m (directionSchedule (sigmaSum m x) (iotaRootFlat m x) c₂) :=
      add_left_cancel (h1.symm.trans h2)
    have hdir := hstd_inj hstd
    exact hne ((bijective_directionSchedule (sigmaSum m x) (iotaRootFlat m x)).1 hdir)
  · ext ⟨x, y⟩
    simp only [Set.mem_iUnion, mem_colorArcSet_iff, Set.mem_ofPred_eq, directedTorus5_adj]
    constructor
    · rintro ⟨c, hc⟩
      rw [torusColorStep_apply] at hc
      exact ⟨directionSchedule (sigmaSum m x) (iotaRootFlat m x) c, hc⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := (bijective_directionSchedule (sigmaSum m x) (iotaRootFlat m x)).2 i
      exact ⟨c, by rw [torusColorStep_apply, hc]⟩

/-- Constructive form of Theorem `thm:main` (`d5_odd.tex:905-928`): for every odd $m \ge 3$,
the five color subdigraphs `colorDigraph m c` ($c \in \mathbb{Z}_5$) form a directed Hamilton
decomposition of $D_5(m)$. -/
theorem colorDigraph_hamilton_decomposition (m : ℕ) (hodd : Odd m) (hm : 3 ≤ m) :
    HasDirectedHamiltonDecomposition (directedTorus5 m) (colorDigraph m) := by
  have : NeZero m := ⟨by omega⟩
  have hpart := colorArcSet_partition m (by omega)
  have hcycle : ∀ c : ZMod 5, IsHamiltonCycleDigraph (colorDigraph m c) := by
    intro c
    have hRc : IsSingleCycle (colorReturnMap m c) := by
      by_cases hm3 : m = 3
      · subst hm3
        exact m3_finite_return_certificate c
      · have hm5 : 5 ≤ m := by
          rcases hodd with ⟨k, rfl⟩
          omega
        exact (isSingleCycle_colorReturnMap_iff_normalizedReturnG m hm c).mpr
          (cycle_lemma_ge5 m hodd hm5)
    have hHam : (colorDigraph m c).HasDirectedHamiltonCycle :=
      (return_criterion m c (fun t ↦ (matching_table_lemma m hm).2 t c)).mpr hRc
    rw [Digraph.hasDirectedHamiltonCycle_iff] at hHam
    obtain ⟨e, he⟩ := hHam
    have hcard_eq : Nat.card (Vertex m) = Fintype.card (Vertex m) := Nat.card_eq_fintype_card
    have hcard_nz : NeZero (Nat.card (Vertex m)) := by
      rw [hcard_eq]
      change NeZero (Fintype.card (ZMod 5 → ZMod m))
      rw [Fintype.card_fun, ZMod.card, ZMod.card]
      exact ⟨pow_ne_zero 5 (NeZero.ne m)⟩
    let castE : ZMod (Nat.card (Vertex m)) ≃ ZMod (Fintype.card (Vertex m)) :=
      Equiv.cast (congrArg ZMod hcard_eq)
    have hcast_add : ∀ r : ZMod (Nat.card (Vertex m)), castE (r + 1) = castE r + 1 :=
      zmodCast_add_one hcard_eq
    refine ⟨hcard_nz, castE.trans e, fun x y ↦ ?_⟩
    constructor
    · intro hxy
      refine ⟨castE.symm (e.symm x), by simp [Equiv.trans_apply], ?_⟩
      simp only [Equiv.trans_apply, hcast_add, Equiv.apply_symm_apply]
      have h1 := (colorDigraph_adj c (e (e.symm x)) (e (e.symm x + 1))).mp (he (e.symm x))
      have h2 := (colorDigraph_adj c x y).mp hxy
      rw [e.apply_symm_apply] at h1
      exact h2.trans h1.symm
    · rintro ⟨r, rfl, rfl⟩
      simpa [Equiv.trans_apply, hcast_add] using he (castE r)
  have hset : ∀ c : ZMod 5,
      {e : Vertex m × Vertex m | (colorDigraph m c).Adj e.1 e.2} = colorArcSet m c := fun c ↦ by
    ext ⟨x, y⟩
    simp [mem_colorArcSet_iff, colorDigraph_adj]
  exact ⟨fun c ↦ colorDigraph_le_directedTorus5 m c, hcycle,
    by simpa only [hset] using hpart.1, by simpa only [hset] using hpart.2⟩

/-- Theorems `thm:intro-main` and `thm:main` (`d5_odd.tex:68-71, 905-928`): for every odd integer
$m \ge 3$, the arc set of the directed 5-torus $D_5(m)$ decomposes into five directed Hamilton
cycles. -/
theorem hamilton_decomposition_directedTorus5 (m : ℕ) (hodd : Odd m) (hm : 3 ≤ m) :
    ∃ H : ZMod 5 → Digraph (Vertex m),
      HasDirectedHamiltonDecomposition (directedTorus5 m) H :=
  ⟨colorDigraph m, colorDigraph_hamilton_decomposition m hodd hm⟩

/-- Cayley-digraph formulation of Theorem `thm:main` (`d5_odd.tex:905-911`): for every odd integer
$m \ge 3$, the Cayley digraph $\mathrm{Cay}((\mathbb{Z}_m)^5, \{e_0, e_1, e_2, e_3, e_4\})$ admits
a decomposition into five directed Hamilton cycles. -/
theorem hamilton_decomposition_directedTorus5_cayley (m : ℕ) (hodd : Odd m) (hm : 3 ≤ m) :
    ∃ H : ZMod 5 → Digraph (Multiplicative (Vertex m)),
      HasDirectedHamiltonDecomposition
        (Digraph.cayley (Multiplicative (Vertex m)) (multiplicativeTorusGenerators m)) H := by
  let φ := directedTorus5CayleyIso m
  let H : ZMod 5 → Digraph (Multiplicative (Vertex m)) := fun c ↦
    ⟨fun x y ↦ (colorDigraph m c).Adj (φ.symm x) (φ.symm y)⟩
  obtain ⟨hle, hcyc, hdisj, hunion⟩ := colorDigraph_hamilton_decomposition m hodd hm
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro c x y hxy
    have h := φ.map_rel_iff.mpr (hle c hxy)
    simpa [φ] using h
  · intro c
    obtain ⟨hcard_nz, e, he⟩ := hcyc c
    have hcard_eq : Nat.card (Vertex m) = Nat.card (Multiplicative (Vertex m)) :=
      Nat.card_congr φ.toEquiv
    let castE : ZMod (Nat.card (Multiplicative (Vertex m))) ≃ ZMod (Nat.card (Vertex m)) :=
      Equiv.cast (congrArg ZMod hcard_eq.symm)
    have hcast_add : ∀ r : ZMod (Nat.card (Multiplicative (Vertex m))),
        castE (r + 1) = castE r + 1 :=
      zmodCast_add_one hcard_eq.symm
    have hcard_nz' : NeZero (Nat.card (Multiplicative (Vertex m))) := hcard_eq ▸ hcard_nz
    refine ⟨hcard_nz', castE.trans (e.trans φ.toEquiv), fun x y ↦ ?_⟩
    change (colorDigraph m c).Adj (φ.symm x) (φ.symm y) ↔ _
    rw [he]
    constructor
    · rintro ⟨r, hx, hy⟩
      refine ⟨castE.symm r, ?_, ?_⟩
      · simp [Equiv.trans_apply, ← hx]
      · simp [Equiv.trans_apply, hcast_add, ← hy]
    · rintro ⟨r, rfl, rfl⟩
      exact ⟨castE r, by simp [Equiv.trans_apply], by simp [Equiv.trans_apply, hcast_add]⟩
  · intro c₁ _ c₂ _ hne
    rw [Set.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    change (φ.symm x, φ.symm y) ∈ {e : Vertex m × Vertex m | (colorDigraph m c₁).Adj e.1 e.2} at h1
    change (φ.symm x, φ.symm y) ∈ {e : Vertex m × Vertex m | (colorDigraph m c₂).Adj e.1 e.2} at h2
    exact Set.disjoint_left.mp (hdisj trivial trivial hne) h1 h2
  · ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    have hmem :
        (φ.symm x, φ.symm y) ∈
          ⋃ c, {e : Vertex m × Vertex m | (colorDigraph m c).Adj e.1 e.2} ↔
        (φ.symm x, φ.symm y) ∈
          {e : Vertex m × Vertex m | (directedTorus5 m).Adj e.1 e.2} := by
      rw [hunion]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    rw [show (Digraph.cayley (Multiplicative (Vertex m))
          (multiplicativeTorusGenerators m)).Adj x y ↔
        (directedTorus5 m).Adj (φ.symm x) (φ.symm y) by
      simpa using φ.map_rel_iff (a := φ.symm x) (b := φ.symm y)]
    exact hmem

end Papers.arxiv_2604_27140
