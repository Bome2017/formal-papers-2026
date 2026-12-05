module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.EntropyContinuityBase
public import Papers.arxiv_2610_03327.Plateaux

import Mathlib.Data.Set.Countable

/-!
# Symbolic Right-Continuity of Alternating-Order Shift Entropy

This module proves, in Lean under standard Lean axioms, right-continuity of the symbolic entropy
map $b \mapsto h_{\mathrm{top}}(\Omega(a_0, b))$ in the alternating lexicographic order:

* **Boundary regularity reductions**: assuming a jump discontinuity from the right, adjusting $a_0$
  to a left self-admissible boundary yields right self-admissibility and self-inclusion of $b_0$,
  and strong-inductive periodization yields a weak-admissible left boundary $a$ preserving the
  entropy discontinuity.
* **Subsequential convergence of weak-admissible approximants**: approximating $b_N \downarrow b_0$
  via `rightSelfAdjust`, `weakAdjustRight`, and `weakAdjustLeft` forces $v_N \to b_0$ and
  $u_N \to a$ by finite-period pigeonhole and `symEntropy_eq_of_periodic_subset`, contradicting
  continuity of `symEntropy` on weak-admissible pairs (`continuousOn_symEntropy_isWeakAdmissible`).

## Main declarations

* `Papers.arxiv_2610_03327.continuousWithinAt_symEntropy_omegaSpace_right`: symbolic
  right-continuity of $b \mapsto h_{\mathrm{top}}(\Omega(a_0, b))$ on $\{b \mid b_0 \preceq b\}$.
* `Papers.arxiv_2610_03327.continuousWithinAt_symEntropy_omegaSpace_right_altLt`: symbolic
  strict right-continuity on $\{b \mid b_0 \prec b\}$.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`), Section 2.2 and Section 4.1–4.2 symbolic continuity proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology symmDiff

/-! ### 1. Discontinuity transfer and right-boundary regularity -/

private def NotRightCont (a b₀ : ℕ → Sym) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ N : ℕ, ∃ b : ℕ → Sym,
    altLt b₀ b ∧ prefixWord b N = prefixWord b₀ N ∧
      symEntropy (omegaSpace a b) ≤ symEntropy (omegaSpace a b₀) - ε

private theorem head_two_of_altLt_of_head_two {b₀ b : ℕ → Sym} (hb₀ : b₀ 0 = .two)
    (hlt : altLt b₀ b) : b 0 = .two := by
  rcases Sym.eq_one_or_eq_two (b 0) with hb1 | hb2
  · exact (altLt_asymm hlt (altLt_of_head_one_two hb1 hb₀)).elim
  · exact hb2

private theorem false_of_exists_altLt_eq_omegaSpace {a b₀ : ℕ → Sym} {ε : ℝ}
    (hnot : NotRightCont a b₀ ε)
    (hex : ∃ R : ℕ → Sym, altLt b₀ R ∧ omegaSpace a R = omegaSpace a b₀) : False := by
  obtain ⟨hε, hwitness⟩ := hnot
  obtain ⟨R, hbR, homeq⟩ := hex
  obtain ⟨M, hM⟩ := exists_prefix_of_altLt hbR
  obtain ⟨b, _, hb_pref, hle⟩ := hwitness M
  have hbR' : altLt b R := hM b R hb_pref rfl
  have hmono : symEntropy (omegaSpace a R) ≤ symEntropy (omegaSpace a b) :=
    symEntropy_omegaSpace_anti_left_mono_right (altLe_refl a) (altLe_of_altLt hbR')
  rw [homeq] at hmono
  linarith

private theorem notRightCont_of_omegaSpace_countable_symmDiff {a a' b₀ : ℕ → Sym} {ε : ℝ}
    (hb₀ : b₀ 0 = .two) (hnot : NotRightCont a b₀ ε)
    (hdiff : ∀ b : ℕ → Sym, altLe b₀ b → b 0 = .two →
      (symmDiff (omegaSpace a' b) (omegaSpace a b)).Countable) :
    NotRightCont a' b₀ ε := by
  have heq : ∀ b : ℕ → Sym, altLe b₀ b → b 0 = .two →
      symEntropy (omegaSpace a' b) = symEntropy (omegaSpace a b) := fun b hle hb2 ↦
    symEntropy_eq_of_countable_symmDiff (isClosed_omegaSpace a' b)
      (mapsTo_shift_omegaSpace a' b 1) (isClosed_omegaSpace a b) (mapsTo_shift_omegaSpace a b 1)
      (hdiff b hle hb2)
  refine ⟨hnot.1, fun N ↦ ?_⟩
  obtain ⟨b, hb_lt, hb_pref, hle⟩ := hnot.2 N
  have hb2 : b 0 = .two := head_two_of_altLt_of_head_two hb₀ hb_lt
  refine ⟨b, hb_lt, hb_pref, ?_⟩
  rwa [heq b (altLe_of_altLt hb_lt) hb2, heq b₀ (altLe_refl b₀) hb₀]

private theorem notRightCont_right_admissible {a b₀ : ℕ → Sym} {ε : ℝ}
    (ha : IsSelfAdmissibleLeft a) (hb₀0 : b₀ 0 = .two) (hnot : NotRightCont a b₀ ε) :
    IsSelfAdmissibleRight b₀ ∧ b₀ ∈ omegaSpace a b₀ := by
  classical
  have hb₀_self : IsSelfAdmissibleRight b₀ := by
    by_contra hns
    refine false_of_exists_altLt_eq_omegaSpace hnot ?_
    let n := firstRightSelfViolatingTime b₀
    obtain ⟨hn1, hn_head, hn_lt, hn_min, _⟩ := firstRightSelfViolatingTime_spec hb₀0 hns
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨_, heven_adj, _⟩ := right_self_adjust_of_min ha.1 hb₀0 hn1 hn_head hn_lt hn_min
      obtain ⟨hlt, homeq, _⟩ := heven_adj he
      exact ⟨periodizeSeq b₀ n, hlt, homeq.symm⟩
    · let R := prependWord (prefixWord b₀ n) ellZero
      have hbR : altLt b₀ R := by
        have hlt_tail : altLt ellZero (shift n b₀) := altLt_of_head_one_two ellZero_zero hn_head
        conv_lhs => rw [← prependWord_prefixWord_shift b₀ n]
        exact (altLt_prependWord_iff_of_odd ho (prefixWord b₀ n) (shift n b₀) ellZero).mpr hlt_tail
      have homeq : omegaSpace a R = omegaSpace a b₀ := by
        refine Subset.antisymm
          (omegaSpace_anti_left_mono_right (altLe_refl a) (altLe_of_altLt hbR)) fun ω hω k ↦ ?_
        rintro ⟨hka, hkR⟩
        have hle_bω : altLe b₀ (shift k ω) :=
          not_altLt_iff_altLe.mp fun hlt ↦ hω k ⟨hka, hlt⟩
        have hpref_R : prefixWord R n = prefixWord b₀ n := prefixWord_prependWord _ _
        have hpref_ω : prefixWord (shift k ω) n = prefixWord b₀ n :=
          prefixWord_eq_of_altLe_of_prefixWord_eq hle_bω (altLe_of_altLt hkR) hpref_R.symm
        have hb₀_eq : prependWord (prefixWord b₀ n) (shift n b₀) = b₀ :=
          prependWord_prefixWord_shift b₀ n
        have hω_eq : prependWord (prefixWord b₀ n) (shift (k + n) ω) = shift k ω := by
          have hs : shift n (shift k ω) = shift (k + n) ω := by rw [← shift_add, add_comm]
          rw [← hs, ← hpref_ω, prependWord_prefixWord_shift]
        have htail_1 : altLt ellZero (shift (k + n) ω) := by
          rw [← hω_eq] at hkR
          exact (altLt_prependWord_iff_of_odd ho (prefixWord b₀ n) _ ellZero).mp hkR
        have htail_2 : altLe (shift (k + n) ω) (shift n b₀) := by
          rw [← hb₀_eq, ← hω_eq] at hle_bω
          exact (altLe_prependWord_iff_of_odd ho (prefixWord b₀ n) _ _).mp hle_bω
        have hhead_2 : (shift (k + n) ω) 0 = .two := altLt_ellZero_iff_head_two.mp htail_1
        exact hω (k + n) ⟨altLt_of_head_one_two ha.1 hhead_2,
          altLt_of_altLe_of_altLt htail_2 hn_lt⟩
      exact ⟨R, hbR, homeq⟩
  refine ⟨hb₀_self, ?_⟩
  by_contra hnm
  refine false_of_exists_altLt_eq_omegaSpace hnot ?_
  have hex := (notMem_omegaSpace_right_iff hb₀_self).mp hnm
  let q := @Nat.find _ (Classical.decPred _) hex
  obtain ⟨hq1, hq_lt, hq_head⟩ := @Nat.find_spec _ (Classical.decPred _) hex
  have hq_min : ∀ r : ℕ, 1 ≤ r → r < q → ¬ (altLt a (shift r b₀) ∧ (shift r b₀) 0 = .one) :=
    fun r hr1 hrq hbad ↦ @Nat.find_min _ (Classical.decPred _) hex r hrq ⟨hr1, hbad.1, hbad.2⟩
  rcases Nat.even_or_odd q with he | ho
  · obtain ⟨_, heven_adj, _, _⟩ :=
      selfAdmissible_right_adjust_of_min ha hb₀_self hq1 hq_lt hq_head hq_min
    obtain ⟨hlt, homeq⟩ := heven_adj he
    exact ⟨periodizeSeq b₀ q, hlt, homeq⟩
  · let R := prependWord (prefixWord b₀ q) a
    have hbR : altLt b₀ R := by
      conv_lhs => rw [← prependWord_prefixWord_shift b₀ q]
      exact (altLt_prependWord_iff_of_odd ho (prefixWord b₀ q) (shift q b₀) a).mpr hq_lt
    have homeq : omegaSpace a R = omegaSpace a b₀ := by
      refine Subset.antisymm
        (omegaSpace_anti_left_mono_right (altLe_refl a) (altLe_of_altLt hbR)) fun ω hω k ↦ ?_
      rintro ⟨hka, hkR⟩
      have hle_bω : altLe b₀ (shift k ω) :=
        not_altLt_iff_altLe.mp fun hlt ↦ hω k ⟨hka, hlt⟩
      have hpref_R : prefixWord R q = prefixWord b₀ q := prefixWord_prependWord _ _
      have hpref_ω : prefixWord (shift k ω) q = prefixWord b₀ q :=
        prefixWord_eq_of_altLe_of_prefixWord_eq hle_bω (altLe_of_altLt hkR) hpref_R.symm
      have hb₀_eq : prependWord (prefixWord b₀ q) (shift q b₀) = b₀ :=
        prependWord_prefixWord_shift b₀ q
      have hω_eq : prependWord (prefixWord b₀ q) (shift (k + q) ω) = shift k ω := by
        have hs : shift q (shift k ω) = shift (k + q) ω := by rw [← shift_add, add_comm]
        rw [← hs, ← hpref_ω, prependWord_prefixWord_shift]
      have htail_1 : altLt a (shift (k + q) ω) := by
        rw [← hω_eq] at hkR
        exact (altLt_prependWord_iff_of_odd ho (prefixWord b₀ q) _ a).mp hkR
      have htail_2 : altLe (shift (k + q) ω) (shift q b₀) := by
        rw [← hb₀_eq, ← hω_eq] at hle_bω
        exact (altLe_prependWord_iff_of_odd ho (prefixWord b₀ q) _ _).mp hle_bω
      exact hω (k + q) ⟨htail_1,
        altLt_of_altLe_of_altLt htail_2 (altLt_of_head_one_two hq_head hb₀0)⟩
    exact ⟨R, hbR, homeq⟩

/-! ### 2. Left weak-admissibility induction preserving right discontinuity -/

private theorem left_periodizeSeq_step_of_min {u b₀ : ℕ → Sym} {q : ℕ}
    (hu : IsSelfAdmissibleLeft u) (hb₀_self : IsSelfAdmissibleRight b₀)
    (hb₀_mem : b₀ ∈ omegaSpace u b₀) (hq1 : 1 ≤ q)
    (hq_lt : altLt (shift q u) b₀) (hq_head : (shift q u) 0 = .two)
    (hq_min : ∀ r : ℕ, 1 ≤ r → r < q → ¬ (altLt (shift r u) b₀ ∧ (shift r u) 0 = .two)) :
    let u' := periodizeSeq u q
    IsSelfAdmissibleLeft u' ∧ b₀ ∈ omegaSpace u' b₀ ∧
      ∀ b : ℕ → Sym, altLe b₀ b → (symmDiff (omegaSpace u' b) (omegaSpace u b)).Countable := by
  let u' := periodizeSeq u q
  obtain ⟨hu'_self, heven_u', hodd_u', _⟩ :=
    selfAdmissible_left_adjust_of_min hu hb₀_self hq1 hq_lt hq_head hq_min
  have hb₀_mem' : b₀ ∈ omegaSpace u' b₀ := by
    rcases Nat.even_or_odd q with he | ho
    · rw [(heven_u' he).2]; exact hb₀_mem
    · exact (hodd_u' ho).2.1 hb₀_mem
  refine ⟨hu'_self, hb₀_mem', fun b hbb₀ ↦ ?_⟩
  have hqb : altLt (shift q u) b := altLt_of_altLt_of_altLe hq_lt hbb₀
  have hpref_uu' : prefixWord u' q = prefixWord u q := prefixWord_periodizeSeq u q
  have hu_eq : prependWord (prefixWord u q) (shift q u) = u :=
    prependWord_prefixWord_shift u q
  have hu'_eq : prependWord (prefixWord u q) u' = u' := (periodizeSeq_eq_prependWord u q).symm
  rcases Nat.even_or_odd q with he | ho
  · obtain ⟨hu'_lt_u, _⟩ := heven_u' he
    have homeq : omegaSpace u' b = omegaSpace u b := by
      refine Subset.antisymm
        (omegaSpace_anti_left_mono_right (altLe_of_altLt hu'_lt_u) (altLe_refl b))
        fun ω hω k ↦ ?_
      rintro ⟨h1, h2⟩
      let z := shift k ω
      have hz_inv : ∀ m : ℕ, shift (m * q) z ∈ {y | altLt u' y ∧ altLe y u} := fun m ↦ by
        induction m with
        | zero =>
          simp only [zero_mul, shift_zero, mem_ofPred_eq]
          exact ⟨h1, not_altLt_iff_altLe.mp fun hlt ↦ hω k ⟨hlt, h2⟩⟩
        | succ m ih =>
          let y := shift (m * q) z
          have hy1 : altLt u' y := ih.1
          have hy2 : altLe y u := ih.2
          have hpref_y : prefixWord y q = prefixWord u q :=
            (prefixWord_eq_of_altLe_of_prefixWord_eq (altLe_of_altLt hy1) hy2
              hpref_uu').trans hpref_uu'
          have hy_eq : prependWord (prefixWord u q) (shift q y) = y := by
            rw [← hpref_y, prependWord_prefixWord_shift]
          have hq1' : altLt u' (shift q y) := by
            rw [← hu'_eq, ← hy_eq] at hy1
            exact (altLt_prependWord_iff_of_even he (prefixWord u q) u' (shift q y)).mp hy1
          have hq2' : altLe (shift q y) (shift q u) := by
            rw [← hu_eq] at hy2
            rw [← hy_eq] at hy2
            exact (altLe_prependWord_iff_of_even he (prefixWord u q) (shift q y) (shift q u)).mp hy2
          have hq_lt_b : altLt (shift q y) b := altLt_of_altLe_of_altLt hq2' hqb
          have hshift_eq : shift ((m + 1) * q) z = shift q y := by
            dsimp [y]; rw [Nat.succ_mul, shift_add]
          rw [hshift_eq]
          refine ⟨hq1', not_altLt_iff_altLe.mp fun hlt ↦ hω (k + (m * q + q)) ?_⟩
          have hs_eq : shift (k + (m * q + q)) ω = shift q y := by
            dsimp [y, z]; rw [← add_assoc, shift_add, shift_add]
          rw [hs_eq]; exact ⟨hlt, hq_lt_b⟩
      have hzu' : z = u' := by
        ext n
        have hblock := hz_inv (n / q)
        have hpref := prefixWord_eq_of_altLe_of_prefixWord_eq (altLe_of_altLt hblock.1) hblock.2
          hpref_uu'
        have hcomp := prefixWord_eq_iff.mp hpref (n % q) (Nat.mod_lt n hq1)
        have hsplit : (n / q) * q + n % q = n := by rw [Nat.mul_comm, Nat.div_add_mod]
        simp only [shift_apply, hsplit] at hcomp
        rw [hcomp]
        simp only [u', periodizeSeq_apply, Nat.mod_mod]
      exact altLt_irrefl u' (hzu' ▸ h1)
    rw [homeq, symmDiff_self]; exact countable_empty
  · obtain ⟨hu_lt_u', _⟩ := hodd_u' ho
    have hsub : omegaSpace u b ⊆ omegaSpace u' b :=
      omegaSpace_anti_left_mono_right (altLe_of_altLt hu_lt_u') (altLe_refl b)
    have hsdiff : omegaSpace u' b \ omegaSpace u b ⊆ {ω | ∃ m : ℕ, shift m ω = u'} := by
      intro ω ⟨hω', hω⟩
      rw [mem_omegaSpace_iff] at hω; push Not at hω
      obtain ⟨k, hku, hkb⟩ := hω
      have hle_u' : altLe (shift k ω) u' :=
        not_altLt_iff_altLe.mp fun hlt ↦ hω' k ⟨hlt, hkb⟩
      have hpref_ω : prefixWord (shift k ω) q = prefixWord u q :=
        prefixWord_eq_of_altLe_of_prefixWord_eq (altLe_of_altLt hku) hle_u' hpref_uu'.symm
      have hω_eq : prependWord (prefixWord u q) (shift (k + q) ω) = shift k ω := by
        have hs : shift q (shift k ω) = shift (k + q) ω := by rw [← shift_add, add_comm]
        rw [← hs, ← hpref_ω, prependWord_prefixWord_shift]
      have htail_1 : altLe u' (shift (k + q) ω) := by
        rw [← hω_eq, ← hu'_eq] at hle_u'
        exact (altLe_prependWord_iff_of_odd ho (prefixWord u q) (shift (k + q) ω) u').mp hle_u'
      have htail_2 : altLt (shift (k + q) ω) (shift q u) := by
        rw [← hu_eq, ← hω_eq] at hku
        exact (altLt_prependWord_iff_of_odd ho (prefixWord u q) (shift q u)
          (shift (k + q) ω)).mp hku
      have htail_b : altLt (shift (k + q) ω) b := altLt_trans htail_2 hqb
      rcases htail_1 with heq | hlt
      · exact ⟨k + q, heq.symm⟩
      · exact (hω' (k + q) ⟨hlt, htail_b⟩).elim
    rw [symmDiff_def, sdiff_eq_empty.mpr hsub, union_empty]
    exact (countable_preimages_shift u').mono hsdiff

private theorem exists_left_weakAdmissible_aux (N : ℕ) {b₀ : ℕ → Sym}
    (hb₀_self : IsSelfAdmissibleRight b₀) :
    ∀ (u : ℕ → Sym), IsSelfAdmissibleLeft u → b₀ ∈ omegaSpace u b₀ →
      (u ∉ omegaSpace u b₀ →
        ∃ q : ℕ, 1 ≤ q ∧ q ≤ N ∧ altLt (shift q u) b₀ ∧ (shift q u) 0 = .two) →
      ∃ a : ℕ → Sym, IsSelfAdmissibleLeft a ∧ IsWeakAdmissible a b₀ ∧
        ∀ b : ℕ → Sym, altLe b₀ b → (symmDiff (omegaSpace a b) (omegaSpace u b)).Countable := by
  classical
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro u hu hb₀_mem hbound
    by_cases hum : u ∈ omegaSpace u b₀
    · exact ⟨u, hu, ⟨hum, hb₀_mem⟩, fun _ _ ↦ by rw [symmDiff_self]; exact countable_empty⟩
    · obtain ⟨q₀, hq₀1, hq₀N, hq₀_lt, hq₀_head⟩ := hbound hum
      have hex := (notMem_omegaSpace_left_iff hu).mp hum
      let q := @Nat.find _ (Classical.decPred _) hex
      obtain ⟨hq1, hq_lt, hq_head⟩ := @Nat.find_spec _ (Classical.decPred _) hex
      have hq_le : q ≤ q₀ := @Nat.find_min' _ (Classical.decPred _) hex q₀ ⟨hq₀1, hq₀_lt, hq₀_head⟩
      have hq_min : ∀ r : ℕ, 1 ≤ r → r < q → ¬ (altLt (shift r u) b₀ ∧ (shift r u) 0 = .two) :=
        fun r hr1 hrq hbad ↦ @Nat.find_min _ (Classical.decPred _) hex r hrq ⟨hr1, hbad.1, hbad.2⟩
      let u' := periodizeSeq u q
      obtain ⟨hu'_self, hb₀_mem', hdiff⟩ :=
        left_periodizeSeq_step_of_min hu hb₀_self hb₀_mem hq1 hq_lt hq_head hq_min
      by_cases hu'm : u' ∈ omegaSpace u' b₀
      · exact ⟨u', hu'_self, ⟨hu'm, hb₀_mem'⟩, hdiff⟩
      · have hlt_q : q - 1 < N := by omega
        obtain ⟨a, ha_self, ha_weak, hdiff_a⟩ :=
          ih (q - 1) hlt_q u' hu'_self hb₀_mem' fun hnot' ↦ by
          obtain ⟨r, hr1, hr_lt, hr_head⟩ := (notMem_omegaSpace_left_iff hu'_self).mp hnot'
          refine ⟨r % q, ?_, ?_, ?_, ?_⟩
          · by_contra hzero
            have hr0 : r % q = 0 := by omega
            have hshift0 : shift r u' = u' := by
              dsimp only [u']; rw [shift_periodizeSeq_mod u q r, hr0, shift_zero]
            have hcontra : (.one : Sym) = .two := by
              dsimp only [u'] at hshift0
              rw [← hu'_self.1, ← hshift0]; exact hr_head
            exact Sym.noConfusion hcontra
          · exact Nat.le_pred_of_lt (Nat.mod_lt r hq1)
          · rwa [← shift_periodizeSeq_mod u q r]
          · rwa [← shift_periodizeSeq_mod u q r]
        refine ⟨a, ha_self, ha_weak, fun b hbb₀ ↦ ?_⟩
        have hdiff' : (symmDiff (omegaSpace u' b) (omegaSpace u b)).Countable := hdiff b hbb₀
        refine ((hdiff_a b hbb₀).union hdiff').mono fun x hx ↦ ?_
        simp only [symmDiff_def, mem_union, Set.mem_sdiff] at hx ⊢
        by_cases hxu' : x ∈ omegaSpace u' b <;> tauto

private theorem exists_left_weakAdmissible_of_notRightCont {a₀ b₀ : ℕ → Sym} {ε : ℝ}
    (ha₀ : a₀ 0 = .one) (hb₀ : b₀ 0 = .two) (hnot : NotRightCont a₀ b₀ ε) :
    ∃ a : ℕ → Sym, IsSelfAdmissibleLeft a ∧ IsWeakAdmissible a b₀ ∧ NotRightCont a b₀ ε := by
  classical
  let a₁ := leftSelfAdjust a₀
  have ha₁_self : IsSelfAdmissibleLeft a₁ := isSelfAdmissibleLeft_leftSelfAdjust ha₀
  have hnot₁ : NotRightCont a₁ b₀ ε :=
    notRightCont_of_omegaSpace_countable_symmDiff hb₀ hnot fun b _ hb2 ↦
      countable_symmDiff_omegaSpace_leftSelfAdjust ha₀ hb2
  obtain ⟨hb₀_self, hb₀_mem₁⟩ := notRightCont_right_admissible ha₁_self hb₀ hnot₁
  by_cases ha₁m : a₁ ∈ omegaSpace a₁ b₀
  · exact ⟨a₁, ha₁_self, ⟨ha₁m, hb₀_mem₁⟩, hnot₁⟩
  · obtain ⟨q, hq1, hq_lt, hq_head⟩ := (notMem_omegaSpace_left_iff ha₁_self).mp ha₁m
    obtain ⟨a, ha_self, ha_weak, hdiff⟩ :=
      exists_left_weakAdmissible_aux q hb₀_self a₁ ha₁_self hb₀_mem₁
        fun _ ↦ ⟨q, hq1, le_rfl, hq_lt, hq_head⟩
    exact ⟨a, ha_self, ha_weak, notRightCont_of_omegaSpace_countable_symmDiff hb₀ hnot₁
      fun b hbb₀ _ ↦ hdiff b hbb₀⟩

/-! ### 3. Main symbolic right-continuity theorem -/

private theorem eventually_altLt_of_tendsto {x : ℕ → ℕ → Sym} {b₀ y : ℕ → Sym}
    (htend : Tendsto x atTop (𝓝 b₀)) (hby : altLt b₀ y) :
    ∀ᶠ N in atTop, altLt (x N) y := by
  obtain ⟨M, hM⟩ := exists_prefix_of_altLt hby
  have hpref : ∀ᶠ N in atTop, prefixWord (x N) M = prefixWord b₀ M :=
    ((continuous_prefixWord M).tendsto b₀ |>.comp htend)
      ((isOpen_discrete ({prefixWord b₀ M} : Set (Fin M → Sym))).mem_nhds rfl)
  exact hpref.mono fun _ h ↦ hM _ y h rfl

private theorem mem_omegaSpace_of_periodic_of_altLt_seq {a b₀ y : ℕ → Sym}
    {q : ℕ → Sym} {m : ℕ} (hm : 1 ≤ m) (hq_om : q ∈ omegaSpace a b₀)
    (hq_per : shift m q = q) (hq_avoid : ∀ j : ℕ, shift j q ≠ b₀)
    (hy_lt : ∀ r : Fin m, altLt b₀ (shift r.1 q) → altLt y (shift r.1 q)) :
    q ∈ omegaSpace a y := by
  intro j ⟨hja, hjy⟩
  have hm_mod : shift j q = shift (j % m) q := shift_mod_of_shift_eq hq_per j
  rw [hm_mod] at hja hjy
  have hj_le : altLe b₀ (shift (j % m) q) :=
    not_altLt_iff_altLe.mp fun hlt ↦ hq_om (j % m) ⟨hja, hlt⟩
  have hj_lt : altLt b₀ (shift (j % m) q) :=
    altLt_iff_altLe_and_ne.mpr ⟨hj_le, (hq_avoid (j % m)).symm⟩
  exact altLt_asymm (hy_lt ⟨j % m, Nat.mod_lt j hm⟩ hj_lt) hjy

/-- Symbolic right-continuity of `symEntropy (omegaSpace a₀ ·)` at every right boundary `b₀`
($a_0(0) = 1$, $b_0(0) = 2$) along `{b | altLe b₀ b}`. -/
theorem continuousWithinAt_symEntropy_omegaSpace_right {a₀ b₀ : ℕ → Sym}
    (ha₀ : a₀ 0 = .one) (hb₀ : b₀ 0 = .two) :
    ContinuousWithinAt (fun b ↦ symEntropy (omegaSpace a₀ b)) {b | altLe b₀ b} b₀ := by
  classical
  by_cases hb₀_top : b₀ = eOne
  · subst hb₀_top
    have hsub : {b | altLe eOne b} ⊆ ({eOne} : Set (ℕ → Sym)) := fun b hb ↦
      altLe_antisymm (altLe_eOne b) hb
    exact continuousWithinAt_singleton.mono hsub
  · by_contra hnc
    rw [ContinuousWithinAt, Metric.tendsto_nhds] at hnc
    push Not at hnc
    obtain ⟨ε, hε, hnc_ev⟩ := hnc
    have hnot₀ : NotRightCont a₀ b₀ ε := by
      refine ⟨hε, fun N ↦ ?_⟩
      have hnhds : ((fun b : ℕ → Sym ↦ prefixWord b N) ⁻¹' {prefixWord b₀ N}) ∈ 𝓝 b₀ :=
        ((isOpen_discrete ({prefixWord b₀ N} : Set (Fin N → Sym))).preimage
          (continuous_prefixWord N)).mem_nhds rfl
      have hnot_ev := ((hnc_ev.and_eventually (nhdsWithin_le_nhds hnhds)).and_eventually
        self_mem_nhdsWithin).exists
      obtain ⟨b, ⟨hdist, hb_pref⟩, hb_le⟩ := hnot_ev
      change prefixWord b N = prefixWord b₀ N at hb_pref
      change altLe b₀ b at hb_le
      have hne : b ≠ b₀ := fun heq ↦ by
        rw [heq, dist_self] at hdist; linarith
      have hb_lt : altLt b₀ b := altLt_iff_altLe_and_ne.mpr ⟨hb_le, hne.symm⟩
      have hent_le : symEntropy (omegaSpace a₀ b) ≤ symEntropy (omegaSpace a₀ b₀) :=
        symEntropy_omegaSpace_anti_left_mono_right (altLe_refl a₀) hb_le
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hent_le), neg_sub] at hdist
      exact ⟨b, hb_lt, hb_pref, by linarith⟩
    obtain ⟨a, ha_self, hab_weak, hnot⟩ :=
      exists_left_weakAdmissible_of_notRightCont ha₀ hb₀ hnot₀
    have ha0 : a 0 = .one := ha_self.1
    choose b hb_lt hb_pref hb_ent using fun N : ℕ ↦ hnot.2 (max N 1)
    have hb2 : ∀ N, (b N) 0 = .two := fun N ↦ head_two_of_altLt_of_head_two hb₀ (hb_lt N)
    obtain ⟨hb₀_self, _⟩ := notRightCont_right_admissible ha_self hb₀ hnot
    have hb'_self : ∀ N, IsSelfAdmissibleRight (rightSelfAdjust (b N)) :=
      fun N ↦ isSelfAdmissibleRight_rightSelfAdjust (hb2 N)
    let b' : ℕ → ℕ → Sym := fun N ↦ rightSelfAdjust (b N)
    let v : ℕ → ℕ → Sym := fun N ↦ weakAdjustRight a (b' N)
    let u : ℕ → ℕ → Sym := fun N ↦ weakAdjustLeft a (v N)
    have hb'_pref : ∀ N, prefixWord (b' N) (max N 1) = prefixWord b₀ (max N 1) := fun N ↦ by
      refine prefixWord_rightSelfAdjust_eq_of_prefix_eq
        (fun m hm _ ↦ (isSelfAdmissibleRight_iff.mp hb₀_self).2 m hm) (hb2 N) (hb_pref N)
    have hb'_tend : Tendsto b' atTop (𝓝 b₀) := by
      refine tendsto_pi_nhds.mpr fun k ↦ ?_
      rw [nhds_discrete, tendsto_pure]
      refine (eventually_ge_atTop (k + 1)).mono fun N hN ↦ ?_
      exact prefixWord_eq_iff.mp (hb'_pref N) k (by omega)
    have hb'_ent : ∀ N, symEntropy (omegaSpace a (b' N)) = symEntropy (omegaSpace a (b N)) :=
      fun N ↦ symEntropy_eq_of_countable_symmDiff (isClosed_omegaSpace _ _)
        (mapsTo_shift_omegaSpace _ _ 1) (isClosed_omegaSpace _ _) (mapsTo_shift_omegaSpace _ _ 1)
        (countable_symmDiff_omegaSpace_rightSelfAdjust ha0 (hb2 N))
    have hv_spec_all : ∀ N, IsSelfAdmissibleRight (v N) ∧ v N ∈ omegaSpace a (v N) ∧
        symEntropy (omegaSpace a (v N)) = symEntropy (omegaSpace a (b' N)) := fun N ↦ by
      obtain ⟨h1, h2, hcnt, _⟩ := weakAdjustRight_spec ha_self (hb'_self N)
      exact ⟨h1, h2, symEntropy_eq_of_countable_symmDiff (isClosed_omegaSpace _ _)
        (mapsTo_shift_omegaSpace _ _ 1) (isClosed_omegaSpace _ _) (mapsTo_shift_omegaSpace _ _ 1)
        hcnt⟩
    have huv_spec_all : ∀ N, IsSelfAdmissibleLeft (u N) ∧ IsWeakAdmissible (u N) (v N) ∧
        symEntropy (omegaSpace (u N) (v N)) = symEntropy (omegaSpace a (v N)) := fun N ↦ by
      obtain ⟨h1, h2, hsub, hcnt, _⟩ := weakAdjustLeft_spec ha_self (hv_spec_all N).1
      exact ⟨h1, ⟨h2, hsub (hv_spec_all N).2.1⟩,
        symEntropy_eq_of_countable_symmDiff (isClosed_omegaSpace _ _)
          (mapsTo_shift_omegaSpace _ _ 1) (isClosed_omegaSpace _ _) (mapsTo_shift_omegaSpace _ _ 1)
          hcnt⟩
    have hb₀_lt_v : ∀ N, altLt b₀ (v N) := fun N ↦ by
      rw [← not_altLe_iff_altLt]
      intro hle
      have hmono := symEntropy_omegaSpace_anti_left_mono_right (altLe_refl a) hle
      rw [(hv_spec_all N).2.2, hb'_ent N] at hmono
      linarith [hb_ent N, hnot.1]
    have huv_ent : ∀ N, symEntropy (omegaSpace (u N) (v N)) ≤
        symEntropy (omegaSpace a b₀) - ε := fun N ↦ by
      rw [(huv_spec_all N).2.2, (hv_spec_all N).2.2, hb'_ent N]
      exact hb_ent N
    have hv_tend : Tendsto v atTop (𝓝 b₀) := by
      by_contra hnv
      rw [tendsto_pi_nhds] at hnv; push Not at hnv
      obtain ⟨k₀, hk₀⟩ := hnv
      let K₀ := k₀ + 1
      have hinf_bad : ({N : ℕ | prefixWord (v N) K₀ ≠ prefixWord b₀ K₀}).Infinite := by
        rw [nhds_discrete, tendsto_pure, Filter.not_eventually, Filter.frequently_atTop] at hk₀
        exact Set.infinite_of_forall_exists_gt fun M ↦ by
          obtain ⟨N, hNM, hne⟩ := hk₀ (M + 1)
          exact ⟨N, fun hpref ↦ hne (prefixWord_eq_iff.mp hpref k₀ (Nat.lt_succ_self k₀)), by omega⟩
      have hsub_tail :
          ({N : ℕ | prefixWord (v N) K₀ ≠ prefixWord b₀ K₀} \ {N : ℕ | N < K₀}) ⊆
            {N : ℕ | K₀ ≤ N ∧ prefixWord (v N) K₀ ≠ prefixWord b₀ K₀} :=
        fun _ hN ↦ ⟨not_lt.mp hN.2, hN.1⟩
      have hinf_tail :
          ({N : ℕ | K₀ ≤ N ∧ prefixWord (v N) K₀ ≠ prefixWord b₀ K₀}).Infinite :=
        (hinf_bad.sdiff (Set.finite_lt_nat K₀)).mono hsub_tail
      let S_fn : Fin K₀ → Set ℕ := fun p ↦
        {N : ℕ | K₀ ≤ N ∧ prefixWord (v N) K₀ ≠ prefixWord b₀ K₀ ∧
          1 ≤ p.1 ∧ v N = periodizeSeq b₀ p.1 ∧
          (Even (firstRightWeakViolatingTime a (b' N)) ↔ Even p.1)}
      have hcov : {N : ℕ | K₀ ≤ N ∧ prefixWord (v N) K₀ ≠ prefixWord b₀ K₀} ⊆
          ⋃ p : Fin K₀, S_fn p := by
        intro N ⟨hKN, hne_v⟩
        have hpref_b' : prefixWord (b' N) K₀ = prefixWord b₀ K₀ :=
          prefixWord_eq_iff.mpr fun j hj ↦
            prefixWord_eq_iff.mp (hb'_pref N) j (hj.trans_le (hKN.trans (le_max_left N 1)))
        have hnot_mem : b' N ∉ omegaSpace a (b' N) := fun hmem ↦ hne_v <| by
          dsimp only [v]; rwa [weakAdjustRight_of_mem hmem]
        obtain ⟨_, _, _, _, hnot_res⟩ := weakAdjustRight_spec ha_self (hb'_self N)
        obtain ⟨p, hp1, _, hpar, hv_eq, _, _⟩ := hnot_res hnot_mem
        have hp_lt : p < K₀ := by
          by_contra hge
          have hpref_vp : prefixWord (v N) K₀ = prefixWord (b' N) K₀ := by
            change prefixWord (weakAdjustRight a (b' N)) K₀ = prefixWord (b' N) K₀
            rw [hv_eq]
            exact prefixWord_eq_iff.mpr fun j hj ↦ by
              rw [periodizeSeq_apply, Nat.mod_eq_of_lt (hj.trans_le (not_lt.mp hge))]
          exact hne_v (hpref_vp.trans hpref_b')
        refine mem_iUnion.mpr ⟨⟨p, hp_lt⟩, hKN, hne_v, hp1, ?_, hpar⟩
        change weakAdjustRight a (b' N) = periodizeSeq b₀ p
        rw [hv_eq]
        ext t
        rw [periodizeSeq_apply, periodizeSeq_apply]
        exact prefixWord_eq_iff.mp hpref_b' (t % p) ((Nat.mod_lt t hp1).trans hp_lt)
      have hex_p : ∃ p : Fin K₀, (S_fn p).Infinite := by
        by_contra hnone; push Not at hnone
        exact hinf_tail.mono hcov (Set.finite_iUnion hnone)
      obtain ⟨p, hp_inf⟩ := hex_p
      let v_star := periodizeSeq b₀ p.1
      obtain ⟨N₀, hN₀⟩ := hp_inf.nonempty
      have hb₀_lt_vs : altLt b₀ v_star := by
        dsimp only [v_star]; rw [← hN₀.2.2.2.1]; exact hb₀_lt_v N₀
      have hfreq_Sp : ∃ᶠ N in atTop, N ∈ S_fn p := Nat.frequently_atTop_iff_infinite.mpr hp_inf
      rcases Nat.even_or_odd p.1 with he_p | ho_p
      · let Y := omegaSpace a v_star
        have hY_sub : Y ⊆ omegaSpace a b₀ :=
          omegaSpace_anti_left_mono_right (altLe_refl a) (altLe_of_altLt hb₀_lt_vs)
        have hper : ∀ q ∈ omegaSpace a b₀, (∃ m ≥ 1, shift m q = q) →
            (∀ j : ℕ, shift j q ≠ b₀) → q ∈ Y := by
          intro q hq_om ⟨m, hm1, hq_per⟩ hq_avoid
          have hev_m : ∀ r : Fin m, altLt b₀ (shift r.1 q) →
              ∀ᶠ N in atTop, altLt (b' N) (shift r.1 q) :=
            fun _ hlt ↦ eventually_altLt_of_tendsto hb'_tend hlt
          have hev_all : ∀ᶠ N in atTop,
              ∀ r : Fin m, altLt b₀ (shift r.1 q) → altLt (b' N) (shift r.1 q) :=
            Filter.eventually_all.mpr fun r ↦ by
              by_cases hlt : altLt b₀ (shift r.1 q)
              · exact (hev_m r hlt).mono fun _ h _ ↦ h
              · exact Eventually.of_forall fun _ h ↦ (hlt h).elim
          obtain ⟨N, hN_Sp, hN_ev⟩ := (hfreq_Sp.and_eventually hev_all).exists
          have hnot_mem : b' N ∉ omegaSpace a (b' N) := fun hm' ↦ hN_Sp.2.1 <| by
            have hpref_b' : prefixWord (b' N) K₀ = prefixWord b₀ K₀ :=
              prefixWord_eq_iff.mpr fun j hj ↦
                prefixWord_eq_iff.mp (hb'_pref N) j (hj.trans_le (hN_Sp.1.trans (le_max_left N 1)))
            have hvN_eq : v N = b' N := weakAdjustRight_of_mem hm'
            rwa [hvN_eq]
          obtain ⟨_, _, _, _, hnot_res⟩ := weakAdjustRight_spec ha_self (hb'_self N)
          obtain ⟨_, _, _, _, _, hev_fn, _⟩ := hnot_res hnot_mem
          have he_v : Even (firstRightWeakViolatingTime a (b' N)) := hN_Sp.2.2.2.2.mpr he_p
          have homeq_N : omegaSpace a v_star = omegaSpace a (b' N) := by
            dsimp only [v_star]; rw [← hN_Sp.2.2.2.1]; exact (hev_fn he_v).2
          rw [show Y = omegaSpace a v_star from rfl, homeq_N]
          exact mem_omegaSpace_of_periodic_of_altLt_seq hm1 hq_om hq_per hq_avoid hN_ev
        have hent_eq : symEntropy Y = symEntropy (omegaSpace a b₀) :=
          symEntropy_eq_of_periodic_subset ha0 hb₀ (isClosed_omegaSpace a v_star)
            (mapsTo_shift_omegaSpace a v_star 1) hY_sub (omegaSpace_nonempty a v_star) hper
        have hv_eq_N₀ : symEntropy Y = symEntropy (omegaSpace a (v N₀)) := by
          dsimp only [Y, v_star]; rw [← hN₀.2.2.2.1]
        rw [hv_eq_N₀, (hv_spec_all N₀).2.2, hb'_ent N₀] at hent_eq
        linarith [hb_ent N₀, hent_eq, hnot.1]
      · have hev_lt := eventually_altLt_of_tendsto hb'_tend hb₀_lt_vs
        obtain ⟨N, hN_Sp, hN_lt⟩ := (hfreq_Sp.and_eventually hev_lt).exists
        have hnot_mem : b' N ∉ omegaSpace a (b' N) := fun hm' ↦ hN_Sp.2.1 <| by
          have hpref_b' : prefixWord (b' N) K₀ = prefixWord b₀ K₀ :=
            prefixWord_eq_iff.mpr fun j hj ↦
              prefixWord_eq_iff.mp (hb'_pref N) j (hj.trans_le (hN_Sp.1.trans (le_max_left N 1)))
          have hvN_eq : v N = b' N := weakAdjustRight_of_mem hm'
          rwa [hvN_eq]
        obtain ⟨_, _, _, _, hnot_res⟩ := weakAdjustRight_spec ha_self (hb'_self N)
        obtain ⟨_, _, _, _, _, _, hod_fn⟩ := hnot_res hnot_mem
        have ho_v : Odd (firstRightWeakViolatingTime a (b' N)) := by
          rcases Nat.even_or_odd (firstRightWeakViolatingTime a (b' N)) with he | ho
          · exact (Nat.not_even_iff_odd.mpr ho_p (hN_Sp.2.2.2.2.mp he)).elim
          · exact ho
        have hvs_lt_b' : altLt v_star (b' N) := by
          dsimp only [v_star]; rw [← hN_Sp.2.2.2.1]; exact (hod_fn ho_v).1
        exact altLt_asymm hN_lt hvs_lt_b'
    have hu_tend : Tendsto u atTop (𝓝 a) := by
      by_contra hnu
      rw [tendsto_pi_nhds] at hnu; push Not at hnu
      obtain ⟨k₀, hk₀⟩ := hnu
      let K₀ := k₀ + 1
      have hinf_bad : ({N : ℕ | prefixWord (u N) K₀ ≠ prefixWord a K₀}).Infinite := by
        rw [nhds_discrete, tendsto_pure, Filter.not_eventually, Filter.frequently_atTop] at hk₀
        exact Set.infinite_of_forall_exists_gt fun M ↦ by
          obtain ⟨N, hNM, hne⟩ := hk₀ (M + 1)
          exact ⟨N, fun hpref ↦ hne (prefixWord_eq_iff.mp hpref k₀ (Nat.lt_succ_self k₀)), by omega⟩
      let S_fn : Fin K₀ → Set ℕ := fun p ↦ {N : ℕ | prefixWord (u N) K₀ ≠ prefixWord a K₀ ∧
        1 ≤ p.1 ∧ u N = periodizeSeq a p.1 ∧
        ((altLt (u N) a ∧ omegaSpace (u N) (v N) = omegaSpace a (v N) ∧ Even p.1) ∨
          (altLt a (u N) ∧ Odd p.1))}
      have hcov : {N : ℕ | prefixWord (u N) K₀ ≠ prefixWord a K₀} ⊆ ⋃ p : Fin K₀, S_fn p := by
        intro N hne_u
        obtain ⟨_, _, _, _, hdir⟩ := weakAdjustLeft_spec ha_self (hv_spec_all N).1
        rcases hdir with heq | ⟨hlt, homeq, p, hp1, he_p, hueq⟩ | ⟨hlt, p, hp1, ho_p, hueq⟩
        · exact (hne_u (by dsimp only [u]; rw [heq])).elim
        · have hp_lt : p < K₀ := by
            by_contra hge
            have hpref_up : prefixWord (u N) K₀ = prefixWord a K₀ := by
              change prefixWord (weakAdjustLeft a (v N)) K₀ = prefixWord a K₀
              rw [hueq]
              exact prefixWord_eq_iff.mpr fun j hj ↦ by
                rw [periodizeSeq_apply, Nat.mod_eq_of_lt (hj.trans_le (not_lt.mp hge))]
            exact hne_u hpref_up
          exact mem_iUnion.mpr ⟨⟨p, hp_lt⟩, hne_u, hp1, hueq, Or.inl ⟨hlt, homeq, he_p⟩⟩
        · have hp_lt : p < K₀ := by
            by_contra hge
            have hpref_up : prefixWord (u N) K₀ = prefixWord a K₀ := by
              change prefixWord (weakAdjustLeft a (v N)) K₀ = prefixWord a K₀
              rw [hueq]
              exact prefixWord_eq_iff.mpr fun j hj ↦ by
                rw [periodizeSeq_apply, Nat.mod_eq_of_lt (hj.trans_le (not_lt.mp hge))]
            exact hne_u hpref_up
          exact mem_iUnion.mpr ⟨⟨p, hp_lt⟩, hne_u, hp1, hueq, Or.inr ⟨hlt, ho_p⟩⟩
      have hex_p : ∃ p : Fin K₀, (S_fn p).Infinite := by
        by_contra hnone; push Not at hnone
        exact hinf_bad.mono hcov (Set.finite_iUnion hnone)
      obtain ⟨p, hp_inf⟩ := hex_p
      let S_p := S_fn p
      let u_star := periodizeSeq a p.1
      obtain ⟨N₀, hN₀⟩ := hp_inf.nonempty
      have hu_star_0 : u_star 0 = .one := by
        simpa [u_star, periodizeSeq_apply] using ha0
      have huv_tend : Tendsto (fun N : ℕ ↦ (u_star, v N)) (atTop ⊓ 𝓟 S_p) (𝓝 (u_star, b₀)) :=
        tendsto_const_nhds.prodMk_nhds (hv_tend.mono_left inf_le_left)
      have hne_bot : (atTop ⊓ 𝓟 S_p).NeBot :=
        Filter.inf_principal_neBot_iff.mpr fun U hU ↦
          let ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hU
          let ⟨N, hNS, hMN⟩ := hp_inf.exists_gt M
          ⟨N, hM N hMN.le, hNS⟩
      have hmem_cl : ∀ᶠ N in (atTop ⊓ 𝓟 S_p),
          (u_star, v N) ∈ {q : (ℕ → Sym) × (ℕ → Sym) | IsWeakAdmissible q.1 q.2} :=
        eventually_inf_principal.mpr (Eventually.of_forall fun N hN ↦ by
          dsimp only [u_star]; rw [← hN.2.2.1]; exact (huv_spec_all N).2.1)
      have hw_star : IsWeakAdmissible u_star b₀ :=
        isClosed_isWeakAdmissible.mem_of_tendsto huv_tend hmem_cl
      have hpair_ev : ∀ᶠ N in (atTop ⊓ 𝓟 S_p), (u_star, v N) ∈
          {q : (ℕ → Sym) × (ℕ → Sym) | q.1 0 = .one ∧ q.2 0 = .two ∧ IsWeakAdmissible q.1 q.2} :=
        eventually_inf_principal.mpr (Eventually.of_forall fun N hN ↦
          ⟨hu_star_0, (hv_spec_all N).1.1, by
            dsimp only [u_star]; rw [← hN.2.2.1]; exact (huv_spec_all N).2.1⟩)
      have hcont := continuousOn_symEntropy_isWeakAdmissible (u_star, b₀)
        ⟨hu_star_0, hb₀, hw_star⟩
      have hent_tend := hcont.tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨huv_tend, hpair_ev⟩)
      have hent_star_le : symEntropy (omegaSpace u_star b₀) ≤
          symEntropy (omegaSpace a b₀) - ε :=
        le_of_tendsto hent_tend (eventually_inf_principal.mpr (Eventually.of_forall fun N hN ↦ by
          dsimp only [u_star]; rw [← hN.2.2.1]; exact huv_ent N))
      rcases hN₀.2.2.2 with ⟨hlt_ua, _, he_p⟩ | ⟨hlt_au, _⟩
      · let Y := omegaSpace u_star b₀
        have hY_sub : Y ⊆ omegaSpace a b₀ :=
          omegaSpace_anti_left_mono_right
            (altLe_of_altLt (by dsimp only [u_star]; rw [← hN₀.2.2.1]; exact hlt_ua))
            (altLe_refl b₀)
        have hper : ∀ q ∈ omegaSpace a b₀, (∃ m ≥ 1, shift m q = q) →
            (∀ j : ℕ, shift j q ≠ b₀) → q ∈ Y := by
          intro q hq_om ⟨m, hm1, hq_per⟩ hq_avoid
          have hev_all : ∀ᶠ N in atTop,
              ∀ r : Fin m, altLt b₀ (shift r.1 q) → altLt (v N) (shift r.1 q) :=
            Filter.eventually_all.mpr fun r ↦ by
              by_cases hlt : altLt b₀ (shift r.1 q)
              · exact (eventually_altLt_of_tendsto hv_tend hlt).mono fun _ h _ ↦ h
              · exact Eventually.of_forall fun _ h ↦ (hlt h).elim
          have hfreq_Sp2 : ∃ᶠ N in atTop, N ∈ S_p := Nat.frequently_atTop_iff_infinite.mpr hp_inf
          obtain ⟨N, hN_Sp, hN_ev⟩ := (hfreq_Sp2.and_eventually hev_all).exists
          have hq_av : q ∈ omegaSpace a (v N) :=
            mem_omegaSpace_of_periodic_of_altLt_seq hm1 hq_om hq_per hq_avoid hN_ev
          have homeq_N : omegaSpace u_star (v N) = omegaSpace a (v N) := by
            rcases hN_Sp.2.2.2 with ⟨_, homeq, _⟩ | ⟨_, ho_p⟩
            · dsimp only [u_star]; rw [← hN_Sp.2.2.1]; exact homeq
            · exact (Nat.not_even_iff_odd.mpr ho_p he_p).elim
          have hsub_v : omegaSpace u_star (v N) ⊆ omegaSpace u_star b₀ :=
            omegaSpace_anti_left_mono_right (altLe_refl u_star) (altLe_of_altLt (hb₀_lt_v N))
          exact hsub_v (homeq_N ▸ hq_av)
        have hent_eq : symEntropy Y = symEntropy (omegaSpace a b₀) :=
          symEntropy_eq_of_periodic_subset ha0 hb₀ (isClosed_omegaSpace u_star b₀)
            (mapsTo_shift_omegaSpace u_star b₀ 1) hY_sub (omegaSpace_nonempty u_star b₀) hper
        dsimp only [Y] at hent_eq
        linarith [hent_star_le, hent_eq, hnot.1]
      · have hlt_austar : altLt a u_star := by
          dsimp only [u_star]; rw [← hN₀.2.2.1]; exact hlt_au
        have hle_mono := symEntropy_omegaSpace_anti_left_mono_right
          (altLe_of_altLt hlt_austar) (altLe_refl b₀)
        linarith [hent_star_le, hle_mono, hnot.1]
    have hpair_tend : Tendsto (fun N : ℕ ↦ (u N, v N)) atTop (𝓝 (a, b₀)) :=
      hu_tend.prodMk_nhds hv_tend
    have hcont := continuousOn_symEntropy_isWeakAdmissible (a, b₀) ⟨ha0, hb₀, hab_weak⟩
    have hent_tend := hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hpair_tend, Eventually.of_forall fun N ↦
        ⟨(huv_spec_all N).1.1, (hv_spec_all N).1.1, (huv_spec_all N).2.1⟩⟩)
    have hle_lim : symEntropy (omegaSpace a b₀) ≤ symEntropy (omegaSpace a b₀) - ε :=
      le_of_tendsto hent_tend (Eventually.of_forall huv_ent)
    linarith [hnot.1]

/-- Symbolic right-continuity of `symEntropy (omegaSpace a₀ ·)` along `{b | altLt b₀ b}`. -/
theorem continuousWithinAt_symEntropy_omegaSpace_right_altLt {a₀ b₀ : ℕ → Sym}
    (ha₀ : a₀ 0 = .one) (hb₀ : b₀ 0 = .two) :
    ContinuousWithinAt (fun b ↦ symEntropy (omegaSpace a₀ b)) {b | altLt b₀ b} b₀ :=
  (continuousWithinAt_symEntropy_omegaSpace_right ha₀ hb₀).mono fun _ h ↦ altLe_of_altLt h

end Papers.arxiv_2610_03327
