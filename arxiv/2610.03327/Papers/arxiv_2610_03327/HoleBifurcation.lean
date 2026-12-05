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

public import Papers.arxiv_2610_03327.DLMRealization
public import Papers.arxiv_2610_03327.NegDoublingOpen
public import Papers.arxiv_2610_03327.SymbolicAdjustments

import Mathlib.Data.Set.Countable

/-!
# Negative-Doubling Hole Correspondence and Right-Boundary Bifurcation Sets

This module establishes, in Lean with standard axioms, the two-way correspondence between
decreasing Lorenz maps and holes of the negative doubling map $T_{-2}$, the precritical boundary
counterexample at $(1 1 r_0, r_0)$ showing that numerical addresses $(3 / 8, 1 / 2)$ without the
strict inequality $1 / 2 < b$ fail to recover the lower boundary sequence, the countable-difference
realization corollary for adjusted self-admissible pairs, and the symbolic characterization of the
right-boundary bifurcation set $E(\mathbf{a})$.

## Main declarations

* `Papers.arxiv_2610_03327.exists_dlm_of_negDoubling_hole`,
  `Papers.arxiv_2610_03327.IsDecreasingLorenzMap.hole_correspondence`: forward and converse
  correspondence between decreasing Lorenz maps and negative-doubling holes, including the empty
  hole at $(\ell_0, r_0)$.
* `Papers.arxiv_2610_03327.three_eighths_dlm_counterexample`: the pair $(1 1 r_0, r_0)$ is
  weak-admissible with $\sigma(1 1 r_0) \prec \sigma(r_0)$, realized by a decreasing Lorenz map,
  and has negative-doubling addresses $(3 / 8, 1 / 2)$, yet
  $\tau_{-2}(3 / 8-) = 1 1 \ell_0 \ne 1 1 r_0$ and
  $\Omega(\tau_{-2}(3 / 8-), \tau_{-2}(1 / 2+)) \ne \Omega(1 1 r_0, r_0)$.
* `Papers.arxiv_2610_03327.exists_dlm_countable_symmDiff_of_weakAdjustPair`: realization up to
  countable symmetric difference for self-admissible pairs whose weak-admissible adjustment
  satisfies the upward jump condition.
* `Papers.arxiv_2610_03327.rightBoundarySeqs`,
  `Papers.arxiv_2610_03327.symBifurcationSet`,
  `Papers.arxiv_2610_03327.geomBifurcationSet`,
  `Papers.arxiv_2610_03327.negDoublingBifurcationSet`,
  `Papers.arxiv_2610_03327.mem_symBifurcationSet_iff_mem_omegaSpace`,
  `Papers.arxiv_2610_03327.mem_symBifurcationSet_negDoubling_iff_mem_omegaSpace`: symbolic and
  geometric right-boundary bifurcation sets and the equivalence
  $\mathbf{b} \in E(\mathbf{a}) \iff \mathbf{b} \in \Omega(\mathbf{a}, \mathbf{b})$.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 1.2 and Section 4.2 proof, $3 / 8$ precritical remark, and
    post-proof adjustment remark: `exists_dlm_of_negDoubling_hole`,
    `IsDecreasingLorenzMap.hole_correspondence`, `three_eighths_dlm_counterexample`,
    `exists_dlm_countable_symmDiff_of_weakAdjustPair`.
  - Section 5.1: `rightBoundarySeqs`, `symBifurcationSet`,
    `geomBifurcationSet`, `negDoublingBifurcationSet`,
    `mem_symBifurcationSet_iff_mem_omegaSpace`,
    `mem_symBifurcationSet_negDoubling_iff_mem_omegaSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. Decreasing Lorenz map correspondence with negative-doubling holes -/

/-- Forward negative-doubling hole realization: for a hole $(a, b)$ of $T_{-2}$ with
$a \in (0, 1 / 2]$ and $b \in [1 / 2, 1)$ whose boundary sequences
$\mathbf{a} = \tau_{-2}(a-)$ and $\mathbf{b} = \tau_{-2}(b+)$ are weak-admissible and satisfy
$\sigma(\mathbf{a}) \prec \sigma(\mathbf{b})$, there exists a decreasing Lorenz map $g$ with
critical point $c$ having kneading pair $(\mathbf{a}, \mathbf{b})$ and
$\Omega(g) = \Omega(\mathbf{a}, \mathbf{b})$. -/
theorem exists_dlm_of_negDoubling_hole {a b : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (1 / 2)) (hb : b ∈ Ico (1 / 2 : ℝ) 1)
    (hAdm : IsWeakAdmissible
      (lowerItinerary negDoublingMap (1 / 2) a) (upperItinerary negDoublingMap (1 / 2) b))
    (hJump : altLt
      (shift 1 (lowerItinerary negDoublingMap (1 / 2) a))
      (shift 1 (upperItinerary negDoublingMap (1 / 2) b))) :
    ∃ (g : ℝ → ℝ) (c : ℝ),
      IsDecreasingLorenzMap g c ∧
        kneadingNeg g c = lowerItinerary negDoublingMap (1 / 2) a ∧
        kneadingPos g c = upperItinerary negDoublingMap (1 / 2) b ∧
        kneadingSpace g c = omegaSpace
          (lowerItinerary negDoublingMap (1 / 2) a) (upperItinerary negDoublingMap (1 / 2) b) :=
  exists_dlm_of_isWeakAdmissible
    (isDecreasingLorenzMap_negDoublingMap.lowerItinerary_zero_eq_one ha)
    (isDecreasingLorenzMap_negDoublingMap.upperItinerary_zero_eq_two hb)
    hAdm hJump

private theorem piNegTwo_notMem_precriticalSet_negDoublingMap {u : ℕ → Sym}
    (hno : ∀ n : ℕ, shift n u ≠ ellZero ∧ shift n u ≠ rZero) :
    piNegTwo u ∉ precriticalSet negDoublingMap (1 / 2) := by
  have hiter : ∀ n : ℕ, negDoublingMap^[n] (piNegTwo u) = piNegTwo (shift n u) ∧
      piNegTwo (shift n u) ≠ 1 / 2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, fun h ↦ ?_⟩
      rcases piNegTwo_eq_half_iff.mp h with heq | heq
      · exact (hno 0).1 (by simpa using heq)
      · exact (hno 0).2 (by simpa using heq)
    | succ n ih =>
      obtain ⟨hfn, hne_half⟩ := ih
      have hfn1 : negDoublingMap^[n + 1] (piNegTwo u) = piNegTwo (shift (n + 1) u) := by
        rw [Function.iterate_succ_apply', hfn, negDoublingMap_piNegTwo_of_ne_half hne_half,
          ← shift_add, add_comm]
      refine ⟨hfn1, fun h ↦ ?_⟩
      rcases piNegTwo_eq_half_iff.mp h with heq | heq
      · exact (hno (n + 1)).1 heq
      · exact (hno (n + 1)).2 heq
  rw [mem_precriticalSet_iff]
  rintro ⟨k, _, _, hfk⟩
  exact (hiter k).2 ((hiter k).1 ▸ hfk)

/-- Converse and geometric hole representation for decreasing Lorenz maps: for every decreasing
Lorenz map $g$ with critical point $c$, kneading pair $(k_-, k_+)$, and negative-base addresses
$a = \pi_{-2}(k_-)$, $b = \pi_{-2}(k_+)$:
1. $(k_-, k_+)$ is weak-admissible and $\Omega(g) = \Omega(k_-, k_+)$;
2. if $0 < a < 1 / 2 < b < 1$, then $\tau_{-2}(a-) = k_-$, $\tau_{-2}(b+) = k_+$, and
   $\Omega(g) = \Omega(\tau_{-2}(a-), \tau_{-2}(b+))$;
3. in the degenerate critical case $(k_-, k_+) = (\ell_0, r_0)$, $a = b = 1 / 2$,
   $\tau_{-2}(1 / 2-) = \ell_0$, $\tau_{-2}(1 / 2+) = r_0$, and
   $\Omega(g) = \Omega(\tau_{-2}(1 / 2-), \tau_{-2}(1 / 2+))$. -/
theorem IsDecreasingLorenzMap.hole_correspondence {g : ℝ → ℝ} {c : ℝ}
    (hg : IsDecreasingLorenzMap g c) :
    let kNeg := kneadingNeg g c
    let kPos := kneadingPos g c
    let a := piNegTwo kNeg
    let b := piNegTwo kPos
    (IsWeakAdmissible kNeg kPos ∧ kneadingSpace g c = omegaSpace kNeg kPos) ∧
      (0 < a ∧ a < 1 / 2 ∧ 1 / 2 < b ∧ b < 1 →
        lowerItinerary negDoublingMap (1 / 2) a = kNeg ∧
          upperItinerary negDoublingMap (1 / 2) b = kPos ∧
          kneadingSpace g c = omegaSpace
            (lowerItinerary negDoublingMap (1 / 2) a)
            (upperItinerary negDoublingMap (1 / 2) b)) ∧
      (kNeg = ellZero ∧ kPos = rZero →
        a = 1 / 2 ∧ b = 1 / 2 ∧
          lowerItinerary negDoublingMap (1 / 2) (1 / 2) = ellZero ∧
          upperItinerary negDoublingMap (1 / 2) (1 / 2) = rZero ∧
          kneadingSpace g c = omegaSpace
            (lowerItinerary negDoublingMap (1 / 2) (1 / 2))
            (upperItinerary negDoublingMap (1 / 2) (1 / 2))) := by
  intro kNeg kPos a b
  have hAdm : IsWeakAdmissible kNeg kPos := hg.isWeakAdmissible
  have hSpace : kneadingSpace g c = omegaSpace kNeg kPos := hg.kneadingSpace_eq_omegaSpace
  refine ⟨⟨hAdm, hSpace⟩, fun ⟨_, ha_half, hb_half, _⟩ ↦ ?_, fun ⟨heqL, heqR⟩ ↦ ?_⟩
  · have hkNeg_lt_ell : altLt kNeg ellZero := altLt_iff_altLe_and_ne.mpr
      ⟨altLe_ellZero_of_head_one hg.kneadingNeg_zero,
        fun h ↦ ha_half.ne (by dsimp [a]; rw [h, piNegTwo_ellZero])⟩
    have hr_lt_kPos : altLt rZero kPos := altLt_iff_altLe_and_ne.mpr
      ⟨altLe_rZero_of_head_two hg.kneadingPos_zero,
        fun h ↦ hb_half.ne (by dsimp [b]; rw [← h, piNegTwo_rZero])⟩
    have hell_in_gap : inAltIoo kNeg kPos ellZero :=
      ⟨hkNeg_lt_ell, altLt_trans altLt_ellZero_rZero hr_lt_kPos⟩
    have hr_in_gap : inAltIoo kNeg kPos rZero :=
      ⟨altLt_trans hkNeg_lt_ell altLt_ellZero_rZero, hr_lt_kPos⟩
    have hno_kNeg : ∀ n : ℕ, shift n kNeg ≠ ellZero ∧ shift n kNeg ≠ rZero := fun n ↦
      ⟨fun h ↦ hAdm.1 n (h ▸ hell_in_gap), fun h ↦ hAdm.1 n (h ▸ hr_in_gap)⟩
    have hno_kPos : ∀ n : ℕ, shift n kPos ≠ ellZero ∧ shift n kPos ≠ rZero := fun n ↦
      ⟨fun h ↦ hAdm.2 n (h ▸ hell_in_gap), fun h ↦ hAdm.2 n (h ▸ hr_in_gap)⟩
    have ha_eq : lowerItinerary negDoublingMap (1 / 2) a = kNeg := by
      rw [isDecreasingLorenzMap_negDoublingMap.lowerItinerary_eq_itinerary
        ⟨piNegTwo_mem_Icc kNeg, piNegTwo_notMem_precriticalSet_negDoublingMap hno_kNeg⟩]
      exact itinerary_negDoublingMap_piNegTwo hno_kNeg
    have hb_eq : upperItinerary negDoublingMap (1 / 2) b = kPos := by
      rw [isDecreasingLorenzMap_negDoublingMap.upperItinerary_eq_itinerary
        ⟨piNegTwo_mem_Icc kPos, piNegTwo_notMem_precriticalSet_negDoublingMap hno_kPos⟩]
      exact itinerary_negDoublingMap_piNegTwo hno_kPos
    exact ⟨ha_eq, hb_eq, by rw [ha_eq, hb_eq, hSpace]⟩
  · have hlow_half : lowerItinerary negDoublingMap (1 / 2) (1 / 2) = ellZero :=
      kneadingNeg_negDoublingMap
    have hupp_half : upperItinerary negDoublingMap (1 / 2) (1 / 2) = rZero :=
      kneadingPos_negDoublingMap
    refine ⟨by dsimp [a]; rw [heqL, piNegTwo_ellZero],
      by dsimp [b]; rw [heqR, piNegTwo_rZero],
      hlow_half, hupp_half, ?_⟩
    rw [hlow_half, hupp_half, hSpace, heqL, heqR]

/-! ### 2. Precritical boundary counterexample at $(1 1 r_0, r_0)$ and adjusted realization -/

/-- The pair $(1 1 r_0, r_0)$ is weak-admissible. -/
theorem isWeakAdmissible_consSym_one_one_rZero_rZero :
    IsWeakAdmissible (consSym .one (consSym .one rZero)) rZero := by
  set kNeg := consSym .one (consSym .one rZero)
  have hout : ∀ z : ℕ → Sym, (z = eZero ∨ z = eOne) → ¬ inAltIoo kNeg rZero z := by
    rintro z (rfl | rfl) <;> simp [inAltIoo_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rcases n with _ | _ | _ | m
    · rw [shift_zero]
      exact fun ⟨h, _⟩ ↦ altLt_irrefl _ h
    · rw [shift_succ_consSym, shift_zero]
      rintro ⟨h, _⟩
      have hlt : altLt (consSym .one rZero) kNeg :=
        (altLt_consSym_iff .one rZero (consSym .one rZero)).mpr
          (altLt_of_head_one_two (consSym_zero .one rZero) rZero_zero)
      exact altLt_asymm hlt h
    · rw [shift_succ_consSym, shift_succ_consSym, shift_zero]
      exact fun ⟨_, h⟩ ↦ altLt_irrefl _ h
    · rw [shift_succ_consSym, shift_succ_consSym, rZero_def, shift_succ_consSym]
      exact hout _ (shift_eOne_eq_or m)
  · cases n with
    | zero =>
      rw [shift_zero]
      exact fun ⟨_, h⟩ ↦ altLt_irrefl _ h
    | succ m =>
      rw [rZero_def, shift_succ_consSym]
      exact hout _ (shift_eOne_eq_or m)

/-- The pair $(1 1 r_0, r_0)$ satisfies the strict jump ordering
$\sigma(1 1 r_0) \prec \sigma(r_0)$. -/
theorem altLt_shift_consSym_one_one_rZero_rZero :
    altLt (shift 1 (consSym .one (consSym .one rZero))) (shift 1 rZero) := by
  rw [shift_one_consSym, shift_one_rZero]
  exact altLt_of_head_one_two (consSym_zero .one rZero) eOne_zero

/-- The sequences $1 1 \ell_0$ and $1 1 r_0$ are distinct. -/
theorem consSym_one_one_ellZero_ne_consSym_one_one_rZero :
    consSym .one (consSym .one ellZero) ≠ consSym .one (consSym .one rZero) := by
  simp [ellZero_ne_rZero]

/-- Numerical addresses alone do not ensure the geometric hole conclusion when $b = 1 / 2$:
the pair $(k_-, k_+) = (1 1 r_0, r_0)$ is weak-admissible with $\sigma(k_-) \prec \sigma(k_+)$,
is realized by some decreasing Lorenz map $g$ with $\Omega(g) = \Omega(1 1 r_0, r_0)$, and has
negative-doubling addresses $a = \pi_{-2}(1 1 r_0) = 3 / 8$ and $b = \pi_{-2}(r_0) = 1 / 2$, yet
$\tau_{-2}(3 / 8-) = 1 1 \ell_0 \ne 1 1 r_0$ and
$\Omega(\tau_{-2}(3 / 8-), \tau_{-2}(1 / 2+)) \ne \Omega(1 1 r_0, r_0)$. -/
theorem three_eighths_dlm_counterexample :
    let kNeg := consSym .one (consSym .one rZero)
    IsWeakAdmissible kNeg rZero ∧
      altLt (shift 1 kNeg) (shift 1 rZero) ∧
      (∃ (g : ℝ → ℝ) (c : ℝ),
        IsDecreasingLorenzMap g c ∧
          kneadingNeg g c = kNeg ∧
          kneadingPos g c = rZero ∧
          kneadingSpace g c = omegaSpace kNeg rZero) ∧
      piNegTwo kNeg = 3 / 8 ∧
      piNegTwo rZero = 1 / 2 ∧
      lowerItinerary negDoublingMap (1 / 2) (3 / 8) = consSym .one (consSym .one ellZero) ∧
      consSym .one (consSym .one ellZero) ≠ kNeg ∧
      lowerItinerary negDoublingMap (1 / 2) (3 / 8) ≠ kNeg ∧
      omegaSpace
        (lowerItinerary negDoublingMap (1 / 2) (3 / 8))
        (upperItinerary negDoublingMap (1 / 2) (1 / 2)) ≠ omegaSpace kNeg rZero := by
  intro kNeg
  have hAdm := isWeakAdmissible_consSym_one_one_rZero_rZero
  have hJump := altLt_shift_consSym_one_one_rZero_rZero
  have hReal := exists_dlm_of_isWeakAdmissible (consSym_zero .one _) rZero_zero hAdm hJump
  have hlow := lowerItinerary_negDoublingMap_three_eighths
  have hne := consSym_one_one_ellZero_ne_consSym_one_one_rZero
  refine ⟨hAdm, hJump, hReal, piNegTwo_consSym_one_one_rZero, piNegTwo_rZero, hlow, hne,
    hlow.trans_ne hne, ?_⟩
  rw [hlow, ← kneadingPos_def, kneadingPos_negDoublingMap]
  intro heq
  have hkNeg_mem : kNeg ∈ omegaSpace (consSym .one (consSym .one ellZero)) rZero :=
    heq.symm ▸ hAdm.1
  have hw_lt_kNeg : altLt (consSym .one (consSym .one ellZero)) kNeg := by
    dsimp [kNeg]
    rw [altLt_consSym_iff, altLt_consSym_iff]
    exact altLt_ellZero_rZero
  have hkNeg_lt_r : altLt kNeg rZero :=
    altLt_of_head_one_two (consSym_zero .one _) rZero_zero
  exact hkNeg_mem 0 ⟨by simpa using hw_lt_kNeg, by simpa using hkNeg_lt_r⟩

/-- Realization up to countable symmetric difference for adjusted self-admissible pairs: if
$(\mathbf{a}, \mathbf{b})$ is self-admissible and its weak-admissible adjustment
$(\mathbf{u}, \mathbf{v}) = \mathrm{weakAdjustPair}(\mathbf{a}, \mathbf{b})$ satisfies
$\sigma(\mathbf{u}) \prec \sigma(\mathbf{v})$, then there exists a decreasing Lorenz map $g$ with
critical point $c$ and kneading pair $(\mathbf{u}, \mathbf{v})$ such that
$\Omega(g) \triangle \Omega(\mathbf{a}, \mathbf{b})$ is countable. -/
theorem exists_dlm_countable_symmDiff_of_weakAdjustPair {ba bb : ℕ → Sym}
    (ha : IsSelfAdmissibleLeft ba) (hb : IsSelfAdmissibleRight bb)
    (hJump : altLt (shift 1 (weakAdjustPair ba bb).1) (shift 1 (weakAdjustPair ba bb).2)) :
    ∃ (g : ℝ → ℝ) (c : ℝ),
      IsDecreasingLorenzMap g c ∧
        kneadingNeg g c = (weakAdjustPair ba bb).1 ∧
        kneadingPos g c = (weakAdjustPair ba bb).2 ∧
        (symmDiff (kneadingSpace g c) (omegaSpace ba bb)).Countable := by
  obtain ⟨hu_self, hv_self, hweak, hcnt, _, _⟩ := weakAdjustPair_spec ha hb
  obtain ⟨g, c, hg, hkN, hkP, hsp⟩ :=
    exists_dlm_of_isWeakAdmissible hu_self.1 hv_self.1 hweak hJump
  exact ⟨g, c, hg, hkN, hkP, hsp ▸ hcnt⟩

/-! ### 3. Symbolic and geometric right-boundary bifurcation sets -/

/-- Set of right-boundary sequences $\tau_{-2}(b+)$ of the negative doubling map for
$b \in [1 / 2, 1)$. -/
def rightBoundarySeqs : Set (ℕ → Sym) :=
  {bb | ∃ b ∈ Ico (1 / 2 : ℝ) 1, bb = upperItinerary negDoublingMap (1 / 2) b}

theorem rightBoundarySeqs_def :
    rightBoundarySeqs =
      {bb | ∃ b ∈ Ico (1 / 2 : ℝ) 1, bb = upperItinerary negDoublingMap (1 / 2) b} := rfl

@[simp, grind =] theorem mem_rightBoundarySeqs_iff {bb : ℕ → Sym} :
    bb ∈ rightBoundarySeqs ↔
      ∃ b ∈ Ico (1 / 2 : ℝ) 1, bb = upperItinerary negDoublingMap (1 / 2) b := Iff.rfl

/-- Every sequence in `rightBoundarySeqs` begins with symbol `.two`. -/
theorem head_eq_two_of_mem_rightBoundarySeqs {bb : ℕ → Sym} (hbb : bb ∈ rightBoundarySeqs) :
    bb 0 = .two := by
  obtain ⟨b, hb, rfl⟩ := hbb
  exact isDecreasingLorenzMap_negDoublingMap.upperItinerary_zero_eq_two hb

/-- The right critical sequence $r_0 = 2(21)^\infty$ belongs to `rightBoundarySeqs`
(realized at $b = 1 / 2$). -/
theorem rZero_mem_rightBoundarySeqs : rZero ∈ rightBoundarySeqs :=
  ⟨1 / 2, ⟨le_rfl, by norm_num⟩, kneadingPos_negDoublingMap.symm⟩

/-- Strict monotonicity of the upper-itinerary map $b \mapsto \tau_{-2}(b+)$ on $[1 / 2, 1)$ with
respect to the alternating order. -/
theorem altLt_upperItinerary_negDoublingMap_of_lt {b₁ b₂ : ℝ}
    (hb₁ : b₁ ∈ Ico (1 / 2 : ℝ) 1) (hb₂ : b₂ ∈ Ico (1 / 2 : ℝ) 1) (hlt : b₁ < b₂) :
    altLt (upperItinerary negDoublingMap (1 / 2) b₁)
      (upperItinerary negDoublingMap (1 / 2) b₂) :=
  altLt_of_altLt_of_altLe
    (isExpansiveDecreasingLorenzMap_negDoublingMap.altLt_upper_lower_of_lt
      ⟨by linarith [hb₁.1], hb₁.2.le⟩ ⟨by linarith [hb₂.1], hb₂.2.le⟩ hlt)
    (isDecreasingLorenzMap_negDoublingMap.altLe_lower_upper ⟨by linarith [hb₂.1], hb₂.2.le⟩)

/-- Local right-hand prefix constancy of $b \mapsto \tau_{-2}(b+)$ on $[1 / 2, 1)$: for every
$b \in [1 / 2, 1)$ and prefix length $N \in \mathbb{N}$, there exists $\delta > 0$ with
$b + \delta \le 1$ such that $\tau_{-2}(b'+)|_N = \tau_{-2}(b+)|_N$ for all
$b' \in (b, b + \delta)$. -/
theorem exists_Ioo_right_prefixWord_upperItinerary_negDoublingMap {b : ℝ}
    (hb : b ∈ Ico (1 / 2 : ℝ) 1) (N : ℕ) :
    ∃ δ > 0, b + δ ≤ 1 ∧
      ∀ b' ∈ Ioo b (b + δ),
        prefixWord (upperItinerary negDoublingMap (1 / 2) b') N =
          prefixWord (upperItinerary negDoublingMap (1 / 2) b) N := by
  obtain ⟨δ, hδ, hbδ, w, hw⟩ :=
    isDecreasingLorenzMap_negDoublingMap.exists_Ioo_right_prefixWord_const
      ⟨by linarith [hb.1], hb.2⟩ N
  have h_eval : ∀ z ∈ Ico b (b + δ),
      prefixWord (upperItinerary negDoublingMap (1 / 2) z) N = w := by
    intro z hz
    have hzIco : z ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hb.1, hz.1], hz.2.trans_le hbδ⟩
    have htend := ((continuous_prefixWord N).tendsto _).comp
      (isDecreasingLorenzMap_negDoublingMap.tendsto_itinerary_nhdsGT hzIco)
    have hev : ∀ᶠ y in 𝓝[>] z, prefixWord (itinerary negDoublingMap (1 / 2) y) N = w := by
      filter_upwards [Ioo_mem_nhdsGT hz.2] with y hy
      exact hw y ⟨hz.1.trans_lt hy.1, hy.2⟩
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  exact ⟨δ, hδ, hbδ, fun b' hb' ↦
    (h_eval b' ⟨hb'.1.le, hb'.2⟩).trans (h_eval b ⟨le_rfl, by linarith⟩).symm⟩

/-- Right-hand filter convergence of $b' \mapsto \tau_{-2}(b'+)$ to $\tau_{-2}(b+)$ at every
$b \in [1 / 2, 1)$. -/
theorem tendsto_upperItinerary_negDoublingMap_nhdsGT {b : ℝ} (hb : b ∈ Ico (1 / 2 : ℝ) 1) :
    Tendsto (upperItinerary negDoublingMap (1 / 2)) (𝓝[>] b)
      (𝓝 (upperItinerary negDoublingMap (1 / 2) b)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  obtain ⟨δ, hδ, _, hpref⟩ :=
    exists_Ioo_right_prefixWord_upperItinerary_negDoublingMap hb (i + 1)
  rw [nhds_discrete, tendsto_pure]
  filter_upwards [Ioo_mem_nhdsGT (by linarith : b < b + δ)] with b' hb'
  exact prefixWord_eq_iff.mp (hpref b' hb') i (Nat.lt_succ_self i)

/-- Right-continuity (`ContinuousWithinAt` on $[b, \infty)$) of $b' \mapsto \tau_{-2}(b'+)$ at
every $b \in [1 / 2, 1)$. -/
theorem continuousWithinAt_upperItinerary_negDoublingMap_Ici {b : ℝ}
    (hb : b ∈ Ico (1 / 2 : ℝ) 1) :
    ContinuousWithinAt (upperItinerary negDoublingMap (1 / 2)) (Ici b) b := by
  rw [ContinuousWithinAt, ← insert_Ioi, nhdsWithin_insert, tendsto_sup]
  exact ⟨tendsto_pure_nhds _ _, tendsto_upperItinerary_negDoublingMap_nhdsGT hb⟩

/-- Symbolic right-boundary bifurcation set $E(\mathbf{a})$: right-boundary sequences
$\mathbf{b} \in \mathrm{rightBoundarySeqs}$ every nonempty cylinder neighborhood of which contains
another right-boundary sequence $\mathbf{b}'$ with
$\Omega(\mathbf{a}, \mathbf{b}') \ne \Omega(\mathbf{a}, \mathbf{b})$. -/
def symBifurcationSet (ba : ℕ → Sym) : Set (ℕ → Sym) :=
  {bb ∈ rightBoundarySeqs | ∀ n : ℕ, 1 ≤ n →
    ∃ bb' ∈ rightBoundarySeqs,
      bb' ≠ bb ∧ prefixWord bb' n = prefixWord bb n ∧ omegaSpace ba bb' ≠ omegaSpace ba bb}

theorem symBifurcationSet_def (ba : ℕ → Sym) :
    symBifurcationSet ba =
      {bb ∈ rightBoundarySeqs | ∀ n : ℕ, 1 ≤ n →
        ∃ bb' ∈ rightBoundarySeqs,
          bb' ≠ bb ∧ prefixWord bb' n = prefixWord bb n ∧
            omegaSpace ba bb' ≠ omegaSpace ba bb} := rfl

@[simp, grind =] theorem mem_symBifurcationSet_iff {ba bb : ℕ → Sym} :
    bb ∈ symBifurcationSet ba ↔
      bb ∈ rightBoundarySeqs ∧ ∀ n : ℕ, 1 ≤ n →
        ∃ bb' ∈ rightBoundarySeqs,
          bb' ≠ bb ∧ prefixWord bb' n = prefixWord bb n ∧
            omegaSpace ba bb' ≠ omegaSpace ba bb := Iff.rfl

/-- Geometric right-boundary bifurcation set for open dynamical systems around critical point $c$
with fixed left hole endpoint $a$. -/
def geomBifurcationSet (f : ℝ → ℝ) (c a : ℝ) : Set ℝ :=
  {b ∈ Ico c 1 | ∀ δ : ℝ, 0 < δ →
    ∃ b' ∈ Ico c 1, 0 < |b - b'| ∧ |b - b'| < δ ∧ survivorSet f c a b' ≠ survivorSet f c a b}

theorem geomBifurcationSet_def (f : ℝ → ℝ) (c a : ℝ) :
    geomBifurcationSet f c a =
      {b ∈ Ico c 1 | ∀ δ : ℝ, 0 < δ →
        ∃ b' ∈ Ico c 1, 0 < |b - b'| ∧ |b - b'| < δ ∧
          survivorSet f c a b' ≠ survivorSet f c a b} := rfl

@[simp, grind =] theorem mem_geomBifurcationSet_iff {f : ℝ → ℝ} {c a b : ℝ} :
    b ∈ geomBifurcationSet f c a ↔
      b ∈ Ico c 1 ∧ ∀ δ : ℝ, 0 < δ →
        ∃ b' ∈ Ico c 1, 0 < |b - b'| ∧ |b - b'| < δ ∧
          survivorSet f c a b' ≠ survivorSet f c a b := Iff.rfl

/-- Geometric right-boundary bifurcation set $E(a)$ of the negative doubling map $T_{-2}$. -/
noncomputable abbrev negDoublingBifurcationSet (a : ℝ) : Set ℝ :=
  geomBifurcationSet negDoublingMap (1 / 2) a

/-- Symbolic characterization of the right-boundary bifurcation set: for any fixed left boundary
sequence $\mathbf{a} \in 1\{1, 2\}^{\mathbb{N}}$ and any $b \in [1 / 2, 1)$ with
$\mathbf{b} = \tau_{-2}(b+)$, $\mathbf{b} \in E(\mathbf{a})$ if and only if
$\mathbf{b} \in \Omega(\mathbf{a}, \mathbf{b})$. -/
theorem mem_symBifurcationSet_iff_mem_omegaSpace {ba : ℕ → Sym} (hba0 : ba 0 = .one)
    {b : ℝ} (hb : b ∈ Ico (1 / 2 : ℝ) 1) :
    let bb := upperItinerary negDoublingMap (1 / 2) b
    bb ∈ symBifurcationSet ba ↔ bb ∈ omegaSpace ba bb := by
  let bb := upperItinerary negDoublingMap (1 / 2) b
  have hbb_mem : bb ∈ rightBoundarySeqs := ⟨b, hb, rfl⟩
  have hbb0 : bb 0 = .two := head_eq_two_of_mem_rightBoundarySeqs hbb_mem
  refine ⟨fun hmem_bif ↦ ?_, fun hmem_om ↦ ⟨hbb_mem, fun n _ ↦ ?_⟩⟩
  · by_contra hnot_om
    rw [mem_omegaSpace_iff] at hnot_om
    push Not at hnot_om
    obtain ⟨n, hna, hnb⟩ := hnot_om
    obtain ⟨M₁, hM₁⟩ := exists_prefix_of_altLt hna
    obtain ⟨M₂, hM₂⟩ := exists_prefix_of_altLt hnb
    let N := max 1 (n + max M₁ M₂)
    have hN1 : 1 ≤ N := le_max_left _ _
    have hunif : ∀ ξ η : ℕ → Sym,
        prefixWord ξ N = prefixWord bb N → prefixWord η N = prefixWord bb N →
        altLt ba (shift n ξ) ∧ altLt (shift n ξ) η := by
      intro ξ η hξ hη
      have hpξ₁ : prefixWord (shift n ξ) M₁ = prefixWord (shift n bb) M₁ :=
        prefixWord_eq_iff.mpr fun j hj ↦
          prefixWord_eq_iff.mp hξ (n + j) (by dsimp [N]; omega)
      have hpξ₂ : prefixWord (shift n ξ) M₂ = prefixWord (shift n bb) M₂ :=
        prefixWord_eq_iff.mpr fun j hj ↦
          prefixWord_eq_iff.mp hξ (n + j) (by dsimp [N]; omega)
      have hpη₂ : prefixWord η M₂ = prefixWord bb M₂ :=
        prefixWord_eq_iff.mpr fun j hj ↦
          prefixWord_eq_iff.mp hη j (by dsimp [N]; omega)
      exact ⟨hM₁ ba (shift n ξ) rfl hpξ₁, hM₂ (shift n ξ) η hpξ₂ hpη₂⟩
    have hconst : ∀ {cSeq dSeq : ℕ → Sym},
        altLe cSeq dSeq →
        prefixWord cSeq N = prefixWord bb N →
        prefixWord dSeq N = prefixWord bb N →
        omegaSpace ba cSeq = omegaSpace ba dSeq := by
      intro cSeq dSeq hcd hpc hpd
      refine Subset.antisymm (fun ω hωc ↦ ?_)
        (omegaSpace_anti_left_mono_right (altLe_refl ba) hcd)
      by_contra hnot_d
      rw [mem_omegaSpace_iff] at hnot_d
      push Not at hnot_d
      obtain ⟨k, hka, hkd⟩ := hnot_d
      let u := shift k ω
      have hcu : altLe cSeq u := not_altLt_iff_altLe.mp fun hlt ↦ hωc k ⟨hka, hlt⟩
      have hpu : prefixWord u N = prefixWord bb N :=
        (prefixWord_eq_of_altLe_of_prefixWord_eq hcu (altLe_of_altLt hkd)
          (hpc.trans hpd.symm)).trans hpc
      obtain ⟨hu1, hu2⟩ := hunif u cSeq hpu hpc
      have hshift_eq : shift n u = shift (k + n) ω := (shift_add k n ω).symm
      exact hωc (k + n) (hshift_eq ▸ ⟨hu1, hu2⟩)
    obtain ⟨bb', _, _, hp_bb', hne_om⟩ := hmem_bif.2 N hN1
    rcases altLe_total bb bb' with hle | hge
    · exact hne_om (hconst hle rfl hp_bb').symm
    · exact hne_om (hconst hge hp_bb' rfl)
  · obtain ⟨δ, hδ, hbδ, hpref⟩ := exists_Ioo_right_prefixWord_upperItinerary_negDoublingMap hb n
    let b' := b + δ / 2
    have hb'_Ioo : b' ∈ Ioo b (b + δ) := ⟨by dsimp [b']; linarith, by dsimp [b']; linarith⟩
    have hb'_Ico : b' ∈ Ico (1 / 2 : ℝ) 1 :=
      ⟨hb.1.trans hb'_Ioo.1.le, hb'_Ioo.2.trans_le hbδ⟩
    let bb' := upperItinerary negDoublingMap (1 / 2) b'
    have hlt_bb : altLt bb bb' := altLt_upperItinerary_negDoublingMap_of_lt hb hb'_Ico hb'_Ioo.1
    have hnot_mem : bb ∉ omegaSpace ba bb' := fun h ↦
      h 0 ⟨by simpa using altLt_of_head_one_two hba0 hbb0, by simpa using hlt_bb⟩
    exact ⟨bb', ⟨b', hb'_Ico, rfl⟩, (altLt_iff_altLe_and_ne.mp hlt_bb).2.symm,
      hpref b' hb'_Ioo, fun heq ↦ hnot_mem (heq ▸ hmem_om)⟩

/-- Specialization of the symbolic bifurcation characterization to negative-doubling holes
$(a, b)$ with $a \in (0, 1 / 2]$ and $b \in [1 / 2, 1)$. -/
theorem mem_symBifurcationSet_negDoubling_iff_mem_omegaSpace {a b : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (1 / 2)) (hb : b ∈ Ico (1 / 2 : ℝ) 1) :
    let ba := lowerItinerary negDoublingMap (1 / 2) a
    let bb := upperItinerary negDoublingMap (1 / 2) b
    bb ∈ symBifurcationSet ba ↔ bb ∈ omegaSpace ba bb :=
  mem_symBifurcationSet_iff_mem_omegaSpace
    (isDecreasingLorenzMap_negDoublingMap.lowerItinerary_zero_eq_one ha) hb

/-- Non-vacuity witness: $r_0 \in E(\ell_0)$ at the critical parameter $b = 1 / 2$. -/
theorem rZero_mem_symBifurcationSet_ellZero : rZero ∈ symBifurcationSet ellZero := by
  have hb : (1 / 2 : ℝ) ∈ Ico (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hiff := mem_symBifurcationSet_iff_mem_omegaSpace ellZero_zero hb
  dsimp only at hiff
  rw [← kneadingPos_def, kneadingPos_negDoublingMap] at hiff
  exact hiff.mpr (by simp)

end Papers.arxiv_2610_03327
