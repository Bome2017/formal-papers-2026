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

public import Papers.arxiv_2610_03327.CantorMooreQuotient
public import Papers.arxiv_2610_03327.NegDoublingOpen

/-!
# Realization of Topologically Expansive Decreasing Lorenz Maps via Circle Quotient

This module constructs and verifies, in Lean with standard axioms, the realized interval map
$f_{(k_-, k_+)} : [0, 1] \to [0, 1]$ and critical point $c_{(k_-, k_+)} \in (0, 1)$ associated with
any decreasing-admissible kneading pair $(k_-, k_+)$:
- for the full critical pair $(\ell_0, r_0)$ (where $\pi_{-2}(\ell_0) = \pi_{-2}(r_0) = 1 / 2$ and
  no circle arcs are collapsed), $f_{(\ell_0, r_0)} = T_{-2}$ with critical point $1 / 2$;
- for any decreasing-admissible pair with $A = \pi_{-2}(k_-) < \pi_{-2}(k_+) = B$, $c = Q(A) = Q(B)$
  under the Cantor–Moore monotone quotient $Q$, and $f_{(k_-, k_+)}$ is induced away from $c$ by
  the orientation-reversing branches $x \mapsto 1 - 2x$ on $[0, A)$ and $x \mapsto 2 - 2x$ on
  $(B, 1]$.

We prove representative-independence (branch semiconjugacy with $Q$), continuity and strict
antitonicity on $[0, c)$ and $(c, 1]$, boundary values $f(0) = 1$ and $f(1) = 0$, the critical
one-sided limits $f(c-) = Q(1 - 2A) < Q(2 - 2B) = f(c+)$, exact recovery of the lower and upper
kneading invariants $(k_-, k_+)$, and topological expansivity for every decreasing-admissible pair.

## Main declarations

* `Papers.arxiv_2610_03327.realizedCrit`,
  `Papers.arxiv_2610_03327.realizedEDLM`: the realized critical point and interval map associated
  with $(k_-, k_+)$.
* `Papers.arxiv_2610_03327.IsDecreasingAdmissible.realizedEDLM_cantorMooreQuotient_left`,
  `Papers.arxiv_2610_03327.IsDecreasingAdmissible.realizedEDLM_cantorMooreQuotient_right`:
  branch semiconjugacy identities $f(Q(x)) = Q(1 - 2x)$ on $[0, A)$ and $f(Q(x)) = Q(2 - 2x)$ on
  $(B, 1]$.
* `Papers.arxiv_2610_03327.IsDecreasingAdmissible.limLeft_realizedEDLM_of_lt`,
  `Papers.arxiv_2610_03327.IsDecreasingAdmissible.limRight_realizedEDLM_of_lt`,
  `Papers.arxiv_2610_03327.IsDecreasingAdmissible.isDecreasingLorenzMap_realizedEDLM`,
  `Papers.arxiv_2610_03327.IsDecreasingAdmissible.kneadingNeg_realizedEDLM`,
  `Papers.arxiv_2610_03327.IsDecreasingAdmissible.kneadingPos_realizedEDLM`,
  `Papers.arxiv_2610_03327.IsDecreasingAdmissible.kneadingSpace_realizedEDLM`: decreasing Lorenz
  map properties, critical limits, and kneading invariant recovery.
* `Papers.arxiv_2610_03327.IsDecreasingAdmissible.isExpansiveDecreasingLorenzMap_realizedEDLM`,
  `Papers.arxiv_2610_03327.exists_edlm_of_isDecreasingAdmissible`: topological expansivity and
  existential realization for all decreasing-admissible pairs.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 3.2: `realizedCrit`,
    `realizedEDLM`, `IsDecreasingAdmissible.realizedEDLM_cantorMooreQuotient_left`,
    `IsDecreasingAdmissible.realizedEDLM_cantorMooreQuotient_right`,
    `IsDecreasingAdmissible.limLeft_realizedEDLM_of_lt`,
    `IsDecreasingAdmissible.limRight_realizedEDLM_of_lt`,
    `IsDecreasingAdmissible.isDecreasingLorenzMap_realizedEDLM`,
    `IsDecreasingAdmissible.kneadingNeg_realizedEDLM`,
    `IsDecreasingAdmissible.kneadingPos_realizedEDLM`,
    `IsDecreasingAdmissible.isExpansiveDecreasingLorenzMap_realizedEDLM`,
    `exists_edlm_of_isDecreasingAdmissible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. Definition of `realizedCrit` and `realizedEDLM` and branch semiconjugacy -/

/-- Critical point $c \in (0, 1)$ of the topologically expansive decreasing Lorenz map realized
from $(k_-, k_+)$: equal to $1 / 2$ for $(\ell_0, r_0)$ and to $Q(\pi_{-2}(k_-))$ otherwise. -/
noncomputable def realizedCrit (kNeg kPos : ℕ → Sym) : ℝ :=
  @ite _ (kNeg = ellZero ∧ kPos = rZero) (Classical.propDecidable _) (1 / 2)
    (cantorMooreQuotient kNeg kPos (piNegTwo kNeg))

theorem realizedCrit_def (kNeg kPos : ℕ → Sym) :
    realizedCrit kNeg kPos =
      @ite _ (kNeg = ellZero ∧ kPos = rZero) (Classical.propDecidable _) (1 / 2)
        (cantorMooreQuotient kNeg kPos (piNegTwo kNeg)) := rfl

/-- Realized topologically expansive decreasing Lorenz map $f_{(k_-, k_+)} : \mathbb{R} \to
\mathbb{R}$ associated with $(k_-, k_+)$: equal to $T_{-2}$ for $(\ell_0, r_0)$, and induced via
the Cantor–Moore quotient $Q$ from $x \mapsto 1 - 2x$ on $[0, \pi_{-2}(k_-))$ and
$x \mapsto 2 - 2x$ on $(\pi_{-2}(k_+), 1]$ otherwise (taking value $0$ at $c$ and outside
$[0, 1]$). -/
noncomputable def realizedEDLM (kNeg kPos : ℕ → Sym) (y : ℝ) : ℝ :=
  @ite _ (kNeg = ellZero ∧ kPos = rZero) (Classical.propDecidable _)
    (negDoublingMap y)
    (let Q := cantorMooreQuotient kNeg kPos
     let c := Q (piNegTwo kNeg)
     @ite _ (y ∈ Ico (0 : ℝ) c) (Classical.propDecidable _)
       (Q (1 - 2 * sInf (Icc 0 (piNegTwo kNeg) ∩ Q ⁻¹' {y})))
       (@ite _ (y ∈ Ioc c 1) (Classical.propDecidable _)
         (Q (2 - 2 * sSup (Icc (piNegTwo kPos) 1 ∩ Q ⁻¹' {y})))
         0))

theorem realizedEDLM_def (kNeg kPos : ℕ → Sym) (y : ℝ) :
    realizedEDLM kNeg kPos y =
      @ite _ (kNeg = ellZero ∧ kPos = rZero) (Classical.propDecidable _)
        (negDoublingMap y)
        (let Q := cantorMooreQuotient kNeg kPos
         let c := Q (piNegTwo kNeg)
         @ite _ (y ∈ Ico (0 : ℝ) c) (Classical.propDecidable _)
           (Q (1 - 2 * sInf (Icc 0 (piNegTwo kNeg) ∩ Q ⁻¹' {y})))
           (@ite _ (y ∈ Ioc c 1) (Classical.propDecidable _)
             (Q (2 - 2 * sSup (Icc (piNegTwo kPos) 1 ∩ Q ⁻¹' {y})))
             0)) := rfl

/-- For the full critical pair $(\ell_0, r_0)$, `realizedCrit` equals $1 / 2$. -/
@[simp] theorem realizedCrit_ellZero_rZero : realizedCrit ellZero rZero = 1 / 2 := by
  classical
  rw [realizedCrit_def, ite_eq_left ⟨rfl, rfl⟩]

/-- For the full critical pair $(\ell_0, r_0)$, `realizedEDLM` coincides with `negDoublingMap`. -/
@[simp] theorem realizedEDLM_ellZero_rZero : realizedEDLM ellZero rZero = negDoublingMap := by
  classical
  ext y
  rw [realizedEDLM_def, ite_eq_left ⟨rfl, rfl⟩]

/-- Away from $(\ell_0, r_0)$, `realizedCrit` equals $Q(\pi_{-2}(k_-))$. -/
theorem realizedCrit_of_ne {kNeg kPos : ℕ → Sym} (hne : ¬ (kNeg = ellZero ∧ kPos = rZero)) :
    realizedCrit kNeg kPos = cantorMooreQuotient kNeg kPos (piNegTwo kNeg) := by
  classical
  rw [realizedCrit_def, ite_eq_right hne]

/-- For a decreasing-admissible pair, $\pi_{-2}(k_-) < \pi_{-2}(k_+)$ holds iff
$(k_-, k_+) \ne (\ell_0, r_0)$. -/
theorem IsDecreasingAdmissible.piNegTwo_lt_iff_ne_ellZero_rZero {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    piNegTwo kNeg < piNegTwo kPos ↔ ¬ (kNeg = ellZero ∧ kPos = rZero) := by
  rw [lt_iff_le_and_ne, ← h.piNegTwo_eq_iff]
  exact ⟨fun ⟨_, hne⟩ ↦ hne,
    fun hne ↦ ⟨h.piNegTwo_kNeg_le_half.trans h.half_le_piNegTwo_kPos, hne⟩⟩

/-- For a decreasing-admissible pair with $\pi_{-2}(k_-) < \pi_{-2}(k_+)$, `realizedCrit` equals
$Q(\pi_{-2}(k_-))$. -/
theorem IsDecreasingAdmissible.realizedCrit_of_lt {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    realizedCrit kNeg kPos = cantorMooreQuotient kNeg kPos (piNegTwo kNeg) :=
  realizedCrit_of_ne (h.piNegTwo_lt_iff_ne_ellZero_rZero.mp hlt)

/-- For a decreasing-admissible pair with $\pi_{-2}(k_-) < \pi_{-2}(k_+)$, `realizedCrit` also
equals $Q(\pi_{-2}(k_+))$. -/
theorem IsDecreasingAdmissible.realizedCrit_eq_cantorMooreQuotient_kPos {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    realizedCrit kNeg kPos = cantorMooreQuotient kNeg kPos (piNegTwo kPos) :=
  (h.realizedCrit_of_lt hlt).trans (h.cantorMooreQuotient_piNegTwo_eq hlt)

/-- `realizedEDLM kNeg kPos` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_realizedEDLM_Icc (kNeg kPos : ℕ → Sym) :
    MapsTo (realizedEDLM kNeg kPos) (Icc 0 1) (Icc 0 1) := by
  classical
  intro y hy
  rw [realizedEDLM_def]
  by_cases hfull : kNeg = ellZero ∧ kPos = rZero
  · rw [ite_eq_left hfull]
    exact isDecreasingLorenzMap_negDoublingMap.mapsTo hy
  · rw [ite_eq_right hfull]
    dsimp only
    split_ifs
    · exact cantorMooreQuotient_mem_Icc kNeg kPos _
    · exact cantorMooreQuotient_mem_Icc kNeg kPos _
    · exact ⟨le_rfl, zero_le_one⟩

private theorem cantorMooreQuotient_mem_Ico_crit {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piNegTwo kNeg)) :
    cantorMooreQuotient kNeg kPos x ∈
      Ico (0 : ℝ) (cantorMooreQuotient kNeg kPos (piNegTwo kNeg)) := by
  refine ⟨(cantorMooreQuotient_mem_Icc kNeg kPos x).1,
    lt_of_le_of_ne (monotone_cantorMooreQuotient kNeg kPos hx.2.le) fun heq ↦ ?_⟩
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le.trans (hlt.le.trans h.piNegTwo_kPos_lt_one.le)⟩
  have hmem : x ∈ Icc (0 : ℝ) 1 ∩
      cantorMooreQuotient kNeg kPos ⁻¹' {cantorMooreQuotient kNeg kPos (piNegTwo kNeg)} :=
    ⟨hx01, heq⟩
  rw [h.inter_preimage_cantorMooreQuotient_piNegTwo hlt] at hmem
  exact hx.2.not_ge hmem.1

private theorem cantorMooreQuotient_mem_Ioc_crit {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {x : ℝ} (hx : x ∈ Ioc (piNegTwo kPos) 1) :
    cantorMooreQuotient kNeg kPos x ∈
      Ioc (cantorMooreQuotient kNeg kPos (piNegTwo kNeg)) 1 := by
  have hQB := h.cantorMooreQuotient_piNegTwo_eq hlt
  refine ⟨lt_of_le_of_ne (hQB.trans_le (monotone_cantorMooreQuotient kNeg kPos hx.1.le))
      fun heq ↦ ?_,
    (cantorMooreQuotient_mem_Icc kNeg kPos x).2⟩
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨(h.piNegTwo_kNeg_pos.trans hlt).le.trans hx.1.le, hx.2⟩
  have hmem : x ∈ Icc (0 : ℝ) 1 ∩
      cantorMooreQuotient kNeg kPos ⁻¹' {cantorMooreQuotient kNeg kPos (piNegTwo kNeg)} :=
    ⟨hx01, heq.symm⟩
  rw [h.inter_preimage_cantorMooreQuotient_piNegTwo hlt] at hmem
  exact hx.1.not_ge hmem.2

private theorem csInf_left_fiber_spec {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {y : ℝ} (hy : y ∈ Ico (0 : ℝ) (cantorMooreQuotient kNeg kPos (piNegTwo kNeg))) :
    let Q := cantorMooreQuotient kNeg kPos
    let x₀ := sInf (Icc 0 (piNegTwo kNeg) ∩ Q ⁻¹' {y})
    x₀ ∈ Ico (0 : ℝ) (piNegTwo kNeg) ∧ Q x₀ = y := by
  intro Q x₀
  let S := Icc 0 (piNegTwo kNeg) ∩ Q ⁻¹' {y}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_singleton.preimage (h.continuous_cantorMooreQuotient hlt))
  have hy_mem : y ∈ Icc (Q 0) (Q (piNegTwo kNeg)) := by
    change y ∈ Icc (cantorMooreQuotient kNeg kPos 0) (cantorMooreQuotient kNeg kPos (piNegTwo kNeg))
    rw [h.cantorMooreQuotient_zero hlt]
    exact ⟨hy.1, hy.2.le⟩
  have hS_ne : S.Nonempty :=
    intermediate_value_Icc h.piNegTwo_kNeg_pos.le
      (h.continuous_cantorMooreQuotient hlt).continuousOn hy_mem
  have hS_bdd : BddBelow S := ⟨0, fun _ hz ↦ hz.1.1⟩
  obtain ⟨hx₀_Icc, hQx₀⟩ := hS_closed.csInf_mem hS_ne hS_bdd
  have hQx₀' : Q x₀ = y := hQx₀
  exact ⟨⟨hx₀_Icc.1, lt_of_le_of_ne hx₀_Icc.2 fun heq ↦ hy.2.ne (heq ▸ hQx₀').symm⟩, hQx₀'⟩

private theorem csSup_right_fiber_spec {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {y : ℝ} (hy : y ∈ Ioc (cantorMooreQuotient kNeg kPos (piNegTwo kNeg)) 1) :
    let Q := cantorMooreQuotient kNeg kPos
    let x₀ := sSup (Icc (piNegTwo kPos) 1 ∩ Q ⁻¹' {y})
    x₀ ∈ Ioc (piNegTwo kPos) 1 ∧ Q x₀ = y := by
  intro Q x₀
  let S := Icc (piNegTwo kPos) 1 ∩ Q ⁻¹' {y}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_singleton.preimage (h.continuous_cantorMooreQuotient hlt))
  have hy_mem : y ∈ Icc (Q (piNegTwo kPos)) (Q 1) := by
    change y ∈ Icc (cantorMooreQuotient kNeg kPos (piNegTwo kPos)) (cantorMooreQuotient kNeg kPos 1)
    rw [← h.cantorMooreQuotient_piNegTwo_eq hlt, h.cantorMooreQuotient_one hlt]
    exact ⟨hy.1.le, hy.2⟩
  have hS_ne : S.Nonempty :=
    intermediate_value_Icc h.piNegTwo_kPos_lt_one.le
      (h.continuous_cantorMooreQuotient hlt).continuousOn hy_mem
  have hS_bdd : BddAbove S := ⟨1, fun _ hz ↦ hz.1.2⟩
  obtain ⟨hx₀_Icc, hQx₀⟩ := hS_closed.csSup_mem hS_ne hS_bdd
  have hQx₀' : Q x₀ = y := hQx₀
  have hneB : x₀ ≠ piNegTwo kPos := fun heq ↦ by
    have hQB : Q (piNegTwo kPos) = Q (piNegTwo kNeg) :=
      (h.cantorMooreQuotient_piNegTwo_eq hlt).symm
    exact hy.1.ne' ((heq ▸ hQx₀').symm.trans hQB)
  exact ⟨⟨lt_of_le_of_ne hx₀_Icc.1 hneB.symm, hx₀_Icc.2⟩, hQx₀'⟩

/-- Left-branch semiconjugacy: for $x \in [0, \pi_{-2}(k_-))$,
$f_{(k_-, k_+)}(Q(x)) = Q(1 - 2x)$. -/
theorem IsDecreasingAdmissible.realizedEDLM_cantorMooreQuotient_left {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (piNegTwo kNeg)) :
    realizedEDLM kNeg kPos (cantorMooreQuotient kNeg kPos x) =
      cantorMooreQuotient kNeg kPos (1 - 2 * x) := by
  classical
  have hne := h.piNegTwo_lt_iff_ne_ellZero_rZero.mp hlt
  have hy := cantorMooreQuotient_mem_Ico_crit h hlt hx
  obtain ⟨hx₀, hQx₀⟩ := csInf_left_fiber_spec h hlt hy
  rw [realizedEDLM_def, ite_eq_right hne]
  dsimp only
  rw [ite_eq_left hy]
  exact (h.cantorMooreQuotient_leftBranch_eq_iff hlt hx₀ hx).mp hQx₀

/-- Right-branch semiconjugacy: for $x \in (\pi_{-2}(k_+), 1]$,
$f_{(k_-, k_+)}(Q(x)) = Q(2 - 2x)$. -/
theorem IsDecreasingAdmissible.realizedEDLM_cantorMooreQuotient_right {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {x : ℝ} (hx : x ∈ Ioc (piNegTwo kPos) 1) :
    realizedEDLM kNeg kPos (cantorMooreQuotient kNeg kPos x) =
      cantorMooreQuotient kNeg kPos (2 - 2 * x) := by
  classical
  have hne := h.piNegTwo_lt_iff_ne_ellZero_rZero.mp hlt
  have hy := cantorMooreQuotient_mem_Ioc_crit h hlt hx
  have hnot_left : ¬ cantorMooreQuotient kNeg kPos x ∈
      Ico (0 : ℝ) (cantorMooreQuotient kNeg kPos (piNegTwo kNeg)) :=
    fun hmem ↦ hy.1.not_gt hmem.2
  obtain ⟨hx₀, hQx₀⟩ := csSup_right_fiber_spec h hlt hy
  rw [realizedEDLM_def, ite_eq_right hne]
  dsimp only
  rw [ite_eq_right hnot_left, ite_eq_left hy]
  exact (h.cantorMooreQuotient_rightBranch_eq_iff hlt hx₀ hx).mp hQx₀

/-! ### 2. Decreasing Lorenz map regularity, critical limits, and kneading invariants -/

private theorem continuousOn_Icc_of_strictAntiOn_image {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hanti : StrictAntiOn f (Icc a b)) (hsurj : f '' Icc a b = Icc (f b) (f a)) :
    ContinuousOn f (Icc a b) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hleft : ∃ δ₁ > 0, ∀ y ∈ Icc a b, x - δ₁ < y → f y < f x + ε := by
    rcases hx.1.eq_or_lt with rfl | hax
    · exact ⟨1, one_pos, fun y hy _ ↦
        (hanti.antitoneOn ⟨le_rfl, hab.le⟩ hy hy.1).trans_lt (by linarith)⟩
    · have hfx_lt_fa : f x < f a := hanti ⟨le_rfl, hab.le⟩ hx hax
      let v := min (f a) (f x + ε / 2)
      have hv_gt : f x < v := lt_min hfx_lt_fa (by linarith)
      have hv_mem : v ∈ Icc (f b) (f a) :=
        ⟨(hanti.antitoneOn hx ⟨hab.le, le_rfl⟩ hx.2).trans hv_gt.le, min_le_left _ _⟩
      rw [← hsurj] at hv_mem
      obtain ⟨x₁, hx₁, hfx₁⟩ := hv_mem
      have hx₁_lt : x₁ < x := by
        by_contra hge
        exact not_le_of_gt hv_gt (hfx₁ ▸ hanti.antitoneOn hx hx₁ (not_lt.mp hge))
      refine ⟨x - x₁, sub_pos.mpr hx₁_lt, fun y hy hyx ↦ ?_⟩
      have hlt_v : f y < v := hfx₁ ▸ hanti hx₁ hy (by linarith)
      exact hlt_v.trans_le ((min_le_right _ _).trans (by linarith))
  have hright : ∃ δ₂ > 0, ∀ y ∈ Icc a b, y < x + δ₂ → f x - ε < f y := by
    rcases hx.2.eq_or_lt with rfl | hxb
    · exact ⟨1, one_pos, fun y hy _ ↦
        (by linarith : f x - ε < f x).trans_le (hanti.antitoneOn hy ⟨hab.le, le_rfl⟩ hy.2)⟩
    · have hfb_lt_fx : f b < f x := hanti hx ⟨hab.le, le_rfl⟩ hxb
      let u := max (f b) (f x - ε / 2)
      have hu_lt : u < f x := max_lt hfb_lt_fx (by linarith)
      have hu_mem : u ∈ Icc (f b) (f a) :=
        ⟨le_max_left _ _, hu_lt.le.trans (hanti.antitoneOn ⟨le_rfl, hab.le⟩ hx hx.1)⟩
      rw [← hsurj] at hu_mem
      obtain ⟨x₂, hx₂, hfx₂⟩ := hu_mem
      have hx_lt_x₂ : x < x₂ := by
        by_contra hle
        exact not_le_of_gt hu_lt (hfx₂ ▸ hanti.antitoneOn hx₂ hx (not_lt.mp hle))
      refine ⟨x₂ - x, sub_pos.mpr hx_lt_x₂, fun y hy hyx ↦ ?_⟩
      have hu_lt_fy : u < f y := hfx₂ ▸ hanti hy hx₂ (by linarith)
      exact (by linarith [le_max_right (f b) (f x - ε / 2)] : f x - ε < u).trans hu_lt_fy
  obtain ⟨δ₁, hδ₁, h₁⟩ := hleft
  obtain ⟨δ₂, hδ₂, h₂⟩ := hright
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist ⊢
  exact ⟨by linarith [h₁ y hy (by linarith [min_le_left δ₁ δ₂])],
    by linarith [h₂ y hy (by linarith [min_le_right δ₁ δ₂])]⟩

/-- Strict antitonicity of `realizedEDLM kNeg kPos` on $[0, c)$ when
$\pi_{-2}(k_-) < \pi_{-2}(k_+)$. -/
theorem IsDecreasingAdmissible.strictAntiOn_left_realizedEDLM_of_lt {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    StrictAntiOn (realizedEDLM kNeg kPos) (Ico 0 (realizedCrit kNeg kPos)) := by
  rw [h.realizedCrit_of_lt hlt]
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  obtain ⟨hx₁, hQx₁⟩ := csInf_left_fiber_spec h hlt hy₁
  obtain ⟨hx₂, hQx₂⟩ := csInf_left_fiber_spec h hlt hy₂
  have hx₁₂ : sInf (Icc 0 (piNegTwo kNeg) ∩ cantorMooreQuotient kNeg kPos ⁻¹' {y₁}) <
      sInf (Icc 0 (piNegTwo kNeg) ∩ cantorMooreQuotient kNeg kPos ⁻¹' {y₂}) := by
    by_contra! hle
    exact hy₁₂.not_ge (hQx₁ ▸ hQx₂ ▸ monotone_cantorMooreQuotient kNeg kPos hle)
  rw [← hQx₁, ← hQx₂, h.realizedEDLM_cantorMooreQuotient_left hlt hx₁,
    h.realizedEDLM_cantorMooreQuotient_left hlt hx₂]
  refine lt_of_le_of_ne
    (monotone_cantorMooreQuotient kNeg kPos (by linarith)) fun heq ↦ ?_
  exact hy₁₂.ne' (hQx₂.symm.trans
    (((h.cantorMooreQuotient_leftBranch_eq_iff hlt hx₂ hx₁).mpr heq).trans hQx₁))

/-- Strict antitonicity of `realizedEDLM kNeg kPos` on $(c, 1]$ when
$\pi_{-2}(k_-) < \pi_{-2}(k_+)$. -/
theorem IsDecreasingAdmissible.strictAntiOn_right_realizedEDLM_of_lt {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    StrictAntiOn (realizedEDLM kNeg kPos) (Ioc (realizedCrit kNeg kPos) 1) := by
  rw [h.realizedCrit_of_lt hlt]
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  obtain ⟨hx₁, hQx₁⟩ := csSup_right_fiber_spec h hlt hy₁
  obtain ⟨hx₂, hQx₂⟩ := csSup_right_fiber_spec h hlt hy₂
  have hx₁₂ : sSup (Icc (piNegTwo kPos) 1 ∩ cantorMooreQuotient kNeg kPos ⁻¹' {y₁}) <
      sSup (Icc (piNegTwo kPos) 1 ∩ cantorMooreQuotient kNeg kPos ⁻¹' {y₂}) := by
    by_contra! hle
    exact hy₁₂.not_ge (hQx₁ ▸ hQx₂ ▸ monotone_cantorMooreQuotient kNeg kPos hle)
  rw [← hQx₁, ← hQx₂, h.realizedEDLM_cantorMooreQuotient_right hlt hx₁,
    h.realizedEDLM_cantorMooreQuotient_right hlt hx₂]
  refine lt_of_le_of_ne
    (monotone_cantorMooreQuotient kNeg kPos (by linarith)) fun heq ↦ ?_
  exact hy₁₂.ne' (hQx₂.symm.trans
    (((h.cantorMooreQuotient_rightBranch_eq_iff hlt hx₂ hx₁).mpr heq).trans hQx₁))

/-- Left boundary value $f_{(k_-, k_+)}(0) = 1$ for every decreasing-admissible pair. -/
theorem IsDecreasingAdmissible.realizedEDLM_zero {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    realizedEDLM kNeg kPos 0 = 1 := by
  by_cases heq : kNeg = ellZero ∧ kPos = rZero
  · rcases heq with ⟨rfl, rfl⟩
    simp
  · have hlt := h.piNegTwo_lt_iff_ne_ellZero_rZero.mpr heq
    have h0 := h.realizedEDLM_cantorMooreQuotient_left hlt ⟨le_rfl, h.piNegTwo_kNeg_pos⟩
    rw [h.cantorMooreQuotient_zero hlt] at h0
    rw [h0, mul_zero, sub_zero, h.cantorMooreQuotient_one hlt]

/-- Right boundary value $f_{(k_-, k_+)}(1) = 0$ for every decreasing-admissible pair. -/
theorem IsDecreasingAdmissible.realizedEDLM_one {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    realizedEDLM kNeg kPos 1 = 0 := by
  by_cases heq : kNeg = ellZero ∧ kPos = rZero
  · rcases heq with ⟨rfl, rfl⟩
    simp
  · have hlt := h.piNegTwo_lt_iff_ne_ellZero_rZero.mpr heq
    have h1 := h.realizedEDLM_cantorMooreQuotient_right hlt ⟨h.piNegTwo_kPos_lt_one, le_rfl⟩
    rw [h.cantorMooreQuotient_one hlt] at h1
    rw [h1, mul_one, sub_self, h.cantorMooreQuotient_zero hlt]

private theorem closedLeftBranch_properties {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    ContinuousOn (realizedEDLM kNeg kPos) (Ico 0 (realizedCrit kNeg kPos)) ∧
      limLeft (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) =
        cantorMooreQuotient kNeg kPos (1 - 2 * piNegTwo kNeg) := by
  classical
  set Q := cantorMooreQuotient kNeg kPos
  set A := piNegTwo kNeg
  set c := realizedCrit kNeg kPos
  have hc_eq : c = Q A := h.realizedCrit_of_lt hlt
  have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := hc_eq ▸ h.cantorMooreQuotient_piNegTwo_mem_Ioo hlt
  let F₁ : ℝ → ℝ := fun y ↦ if y = c then Q (1 - 2 * A) else realizedEDLM kNeg kPos y
  have hF₁_eq : EqOn (realizedEDLM kNeg kPos) F₁ (Ico 0 c) := fun y hy ↦ by
    dsimp [F₁]; rw [ite_eq_right hy.2.ne]
  have hF₁_c : F₁ c = Q (1 - 2 * A) := by dsimp [F₁]; rw [ite_eq_left rfl]
  have hF₁_zero : F₁ 0 = 1 := by
    rw [← hF₁_eq ⟨le_rfl, hc_Ioo.1⟩, h.realizedEDLM_zero]
  have hF₁_Q : ∀ x ∈ Icc 0 A, F₁ (Q x) = Q (1 - 2 * x) := fun x hx ↦ by
    rcases hx.2.eq_or_lt with rfl | hxlt
    · rw [← hc_eq, hF₁_c]
    · have hQx : Q x ∈ Ico 0 c := hc_eq ▸ cantorMooreQuotient_mem_Ico_crit h hlt ⟨hx.1, hxlt⟩
      rw [← hF₁_eq hQx]
      exact h.realizedEDLM_cantorMooreQuotient_left hlt ⟨hx.1, hxlt⟩
  have hF₁_lt_of_Ico : ∀ y ∈ Ico 0 c, F₁ c < F₁ y := fun y hy ↦ by
    let y' := (y + c) / 2
    have hyy' : y < y' := by dsimp [y']; linarith [hy.2]
    have hy'_Ico : y' ∈ Ico 0 c :=
      ⟨by dsimp [y']; linarith [hy.1, hy.2], by dsimp [y']; linarith [hy.2]⟩
    obtain ⟨hx', hQx'⟩ := csInf_left_fiber_spec h hlt (hc_eq ▸ hy'_Ico)
    have hfy' : realizedEDLM kNeg kPos y' = Q (1 - 2 * sInf (Icc 0 A ∩ Q ⁻¹' {y'})) := by
      conv_lhs => rw [← hQx']
      exact h.realizedEDLM_cantorMooreQuotient_left hlt hx'
    have hle : Q (1 - 2 * A) ≤ realizedEDLM kNeg kPos y' := by
      rw [hfy']
      exact monotone_cantorMooreQuotient kNeg kPos (by linarith [hx'.2])
    have hlt_br := h.strictAntiOn_left_realizedEDLM_of_lt hlt hy hy'_Ico hyy'
    rw [hF₁_c, ← hF₁_eq hy]
    exact hle.trans_lt hlt_br
  have hF₁_anti : StrictAntiOn F₁ (Icc 0 c) := by
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    rcases hy₂.2.eq_or_lt with rfl | hy₂c
    · exact hF₁_lt_of_Ico y₁ ⟨hy₁.1, hy₁₂⟩
    · have hy₁c : y₁ < c := hy₁₂.trans hy₂c
      rw [← hF₁_eq ⟨hy₁.1, hy₁c⟩, ← hF₁_eq ⟨hy₂.1, hy₂c⟩]
      exact h.strictAntiOn_left_realizedEDLM_of_lt hlt ⟨hy₁.1, hy₁c⟩ ⟨hy₂.1, hy₂c⟩ hy₁₂
  have hF₁_surj : F₁ '' Icc 0 c = Icc (F₁ c) (F₁ 0) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨hF₁_anti.antitoneOn hy ⟨hc_Ioo.1.le, le_rfl⟩ hy.2,
        hF₁_anti.antitoneOn ⟨le_rfl, hc_Ioo.1.le⟩ hy hy.1⟩
    · rw [hF₁_c, hF₁_zero]
      intro z hz
      have hz' : z ∈ Icc (Q (1 - 2 * A)) (Q (1 - 2 * 0)) := by
        simpa [Q, h.cantorMooreQuotient_one hlt] using hz
      have hcont_comp : ContinuousOn (fun x : ℝ ↦ Q (1 - 2 * x)) (Icc 0 A) :=
        ((h.continuous_cantorMooreQuotient hlt).comp (by fun_prop)).continuousOn
      obtain ⟨x, hx, hQx⟩ := intermediate_value_Icc' h.piNegTwo_kNeg_pos.le hcont_comp hz'
      refine ⟨Q x, ⟨(cantorMooreQuotient_mem_Icc kNeg kPos x).1, ?_⟩, (hF₁_Q x hx).trans hQx⟩
      rw [hc_eq]
      exact monotone_cantorMooreQuotient kNeg kPos hx.2
  have hF₁_cont : ContinuousOn F₁ (Icc 0 c) :=
    continuousOn_Icc_of_strictAntiOn_image hc_Ioo.1 hF₁_anti hF₁_surj
  refine ⟨(hF₁_cont.mono Ico_subset_Icc_self).congr hF₁_eq, ?_⟩
  rw [limLeft_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hdist⟩ :=
      Metric.continuousWithinAt_iff.mp (hF₁_cont c ⟨hc_Ioo.1.le, le_rfl⟩) ε hε
    let y := max 0 (c - δ / 2)
    have hy : y ∈ Ico 0 c := ⟨le_max_left _ _, max_lt hc_Ioo.1 (by linarith)⟩
    have hy_dist : dist y c < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]
      linarith [le_max_right 0 (c - δ / 2)]
    have hfy : realizedEDLM kNeg kPos y < Q (1 - 2 * A) + ε := by
      have hb := hdist ⟨hy.1, hy.2.le⟩ hy_dist
      rw [← hF₁_eq hy, hF₁_c, Real.dist_eq, abs_sub_lt_iff] at hb
      linarith [hb.1]
    have hbdd : BddBelow (realizedEDLM kNeg kPos '' Ico 0 c) := ⟨0, by
      rintro _ ⟨z, hz, rfl⟩
      exact (mapsTo_realizedEDLM_Icc kNeg kPos ⟨hz.1, hz.2.le.trans hc_Ioo.2.le⟩).1⟩
    have hle := csInf_le hbdd (mem_image_of_mem (realizedEDLM kNeg kPos) hy)
    linarith
  · refine le_csInf ⟨realizedEDLM kNeg kPos 0, mem_image_of_mem _ ⟨le_rfl, hc_Ioo.1⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [hF₁_eq hy, ← hF₁_c]
    exact (hF₁_lt_of_Ico y hy).le

private theorem closedRightBranch_properties {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    ContinuousOn (realizedEDLM kNeg kPos) (Ioc (realizedCrit kNeg kPos) 1) ∧
      limRight (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) =
        cantorMooreQuotient kNeg kPos (2 - 2 * piNegTwo kPos) := by
  classical
  set Q := cantorMooreQuotient kNeg kPos
  set B := piNegTwo kPos
  set c := realizedCrit kNeg kPos
  have hc_eqA : c = Q (piNegTwo kNeg) := h.realizedCrit_of_lt hlt
  have hc_eqB : c = Q B := h.realizedCrit_eq_cantorMooreQuotient_kPos hlt
  have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := hc_eqA ▸ h.cantorMooreQuotient_piNegTwo_mem_Ioo hlt
  let F₂ : ℝ → ℝ := fun y ↦ if y = c then Q (2 - 2 * B) else realizedEDLM kNeg kPos y
  have hF₂_eq : EqOn (realizedEDLM kNeg kPos) F₂ (Ioc c 1) := fun y hy ↦ by
    dsimp [F₂]; rw [ite_eq_right hy.1.ne']
  have hF₂_c : F₂ c = Q (2 - 2 * B) := by dsimp [F₂]; rw [ite_eq_left rfl]
  have hF₂_one : F₂ 1 = 0 := by
    rw [← hF₂_eq ⟨hc_Ioo.2, le_rfl⟩, h.realizedEDLM_one]
  have hF₂_Q : ∀ x ∈ Icc B 1, F₂ (Q x) = Q (2 - 2 * x) := fun x hx ↦ by
    rcases hx.1.eq_or_lt with hBx | hxgt
    · subst hBx; rw [← hc_eqB, hF₂_c]
    · have hQx : Q x ∈ Ioc c 1 := hc_eqA ▸ cantorMooreQuotient_mem_Ioc_crit h hlt ⟨hxgt, hx.2⟩
      rw [← hF₂_eq hQx]
      exact h.realizedEDLM_cantorMooreQuotient_right hlt ⟨hxgt, hx.2⟩
  have hF₂_lt_of_Ioc : ∀ y ∈ Ioc c 1, F₂ y < F₂ c := fun y hy ↦ by
    let y' := (c + y) / 2
    have hy'y : y' < y := by dsimp [y']; linarith [hy.1]
    have hy'_Ioc : y' ∈ Ioc c 1 :=
      ⟨by dsimp [y']; linarith [hy.1], by dsimp [y']; linarith [hy.1, hy.2]⟩
    obtain ⟨hx', hQx'⟩ := csSup_right_fiber_spec h hlt (hc_eqA ▸ hy'_Ioc)
    have hfy' : realizedEDLM kNeg kPos y' = Q (2 - 2 * sSup (Icc B 1 ∩ Q ⁻¹' {y'})) := by
      conv_lhs => rw [← hQx']
      exact h.realizedEDLM_cantorMooreQuotient_right hlt hx'
    have hle : realizedEDLM kNeg kPos y' ≤ Q (2 - 2 * B) := by
      rw [hfy']
      exact monotone_cantorMooreQuotient kNeg kPos (by linarith [hx'.1])
    have hlt_br := h.strictAntiOn_right_realizedEDLM_of_lt hlt hy'_Ioc hy hy'y
    rw [hF₂_c, ← hF₂_eq hy]
    exact hlt_br.trans_le hle
  have hF₂_anti : StrictAntiOn F₂ (Icc c 1) := by
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    rcases hy₁.1.eq_or_lt with hcy₁ | hy₁c
    · subst hcy₁
      exact hF₂_lt_of_Ioc y₂ ⟨hy₁₂, hy₂.2⟩
    · have hy₂c : c < y₂ := hy₁c.trans hy₁₂
      rw [← hF₂_eq ⟨hy₁c, hy₁.2⟩, ← hF₂_eq ⟨hy₂c, hy₂.2⟩]
      exact h.strictAntiOn_right_realizedEDLM_of_lt hlt ⟨hy₁c, hy₁.2⟩ ⟨hy₂c, hy₂.2⟩ hy₁₂
  have hF₂_surj : F₂ '' Icc c 1 = Icc (F₂ 1) (F₂ c) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨hF₂_anti.antitoneOn hy ⟨hc_Ioo.2.le, le_rfl⟩ hy.2,
        hF₂_anti.antitoneOn ⟨le_rfl, hc_Ioo.2.le⟩ hy hy.1⟩
    · rw [hF₂_one, hF₂_c]
      intro z hz
      have hz' : z ∈ Icc (Q (2 - 2 * 1)) (Q (2 - 2 * B)) := by
        simpa [Q, h.cantorMooreQuotient_zero hlt] using hz
      have hcont_comp : ContinuousOn (fun x : ℝ ↦ Q (2 - 2 * x)) (Icc B 1) :=
        ((h.continuous_cantorMooreQuotient hlt).comp (by fun_prop)).continuousOn
      obtain ⟨x, hx, hQx⟩ := intermediate_value_Icc' h.piNegTwo_kPos_lt_one.le hcont_comp hz'
      refine ⟨Q x, ⟨?_, (cantorMooreQuotient_mem_Icc kNeg kPos x).2⟩, (hF₂_Q x hx).trans hQx⟩
      rw [hc_eqB]
      exact monotone_cantorMooreQuotient kNeg kPos hx.1
  have hF₂_cont : ContinuousOn F₂ (Icc c 1) :=
    continuousOn_Icc_of_strictAntiOn_image hc_Ioo.2 hF₂_anti hF₂_surj
  refine ⟨(hF₂_cont.mono Ioc_subset_Icc_self).congr hF₂_eq, ?_⟩
  rw [limRight_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨realizedEDLM kNeg kPos 1, mem_image_of_mem _ ⟨hc_Ioo.2, le_rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [hF₂_eq hy, ← hF₂_c]
    exact (hF₂_lt_of_Ioc y hy).le
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hdist⟩ :=
      Metric.continuousWithinAt_iff.mp (hF₂_cont c ⟨le_rfl, hc_Ioo.2.le⟩) ε hε
    let y := min 1 (c + δ / 2)
    have hy : y ∈ Ioc c 1 := ⟨lt_min hc_Ioo.2 (by linarith), min_le_left _ _⟩
    have hy_dist : dist y c < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      linarith [min_le_right 1 (c + δ / 2)]
    have hfy : Q (2 - 2 * B) - ε < realizedEDLM kNeg kPos y := by
      have hb := hdist ⟨hy.1.le, hy.2⟩ hy_dist
      rw [← hF₂_eq hy, hF₂_c, Real.dist_eq, abs_sub_lt_iff] at hb
      linarith [hb.2]
    have hbdd : BddAbove (realizedEDLM kNeg kPos '' Ioc c 1) := ⟨1, by
      rintro _ ⟨z, hz, rfl⟩
      exact (mapsTo_realizedEDLM_Icc kNeg kPos ⟨hc_Ioo.1.le.trans hz.1.le, hz.2⟩).2⟩
    have hle := le_csSup hbdd (mem_image_of_mem (realizedEDLM kNeg kPos) hy)
    linarith

/-- Left critical limit $f_{(k_-, k_+)}(c-) = Q(1 - 2\pi_{-2}(k_-))$ when
$\pi_{-2}(k_-) < \pi_{-2}(k_+)$. -/
theorem IsDecreasingAdmissible.limLeft_realizedEDLM_of_lt {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    limLeft (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) =
      cantorMooreQuotient kNeg kPos (1 - 2 * piNegTwo kNeg) :=
  (closedLeftBranch_properties h hlt).2

/-- Right critical limit $f_{(k_-, k_+)}(c+) = Q(2 - 2\pi_{-2}(k_+))$ when
$\pi_{-2}(k_-) < \pi_{-2}(k_+)$. -/
theorem IsDecreasingAdmissible.limRight_realizedEDLM_of_lt {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    limRight (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) =
      cantorMooreQuotient kNeg kPos (2 - 2 * piNegTwo kPos) :=
  (closedRightBranch_properties h hlt).2

/-- Left-branch continuity of `realizedEDLM kNeg kPos` on $[0, c)$ when
$\pi_{-2}(k_-) < \pi_{-2}(k_+)$. -/
theorem IsDecreasingAdmissible.continuousOn_left_realizedEDLM_of_lt {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    ContinuousOn (realizedEDLM kNeg kPos) (Ico 0 (realizedCrit kNeg kPos)) :=
  (closedLeftBranch_properties h hlt).1

/-- Right-branch continuity of `realizedEDLM kNeg kPos` on $(c, 1]$ when
$\pi_{-2}(k_-) < \pi_{-2}(k_+)$. -/
theorem IsDecreasingAdmissible.continuousOn_right_realizedEDLM_of_lt {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    ContinuousOn (realizedEDLM kNeg kPos) (Ioc (realizedCrit kNeg kPos) 1) :=
  (closedRightBranch_properties h hlt).1

/-- For every decreasing-admissible pair $(k_-, k_+)$, `realizedEDLM kNeg kPos` is a decreasing
Lorenz map with critical point `realizedCrit kNeg kPos`. -/
theorem IsDecreasingAdmissible.isDecreasingLorenzMap_realizedEDLM {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    IsDecreasingLorenzMap (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) := by
  by_cases heq : kNeg = ellZero ∧ kPos = rZero
  · rcases heq with ⟨rfl, rfl⟩
    rw [realizedEDLM_ellZero_rZero, realizedCrit_ellZero_rZero]
    exact isDecreasingLorenzMap_negDoublingMap
  · have hlt := h.piNegTwo_lt_iff_ne_ellZero_rZero.mpr heq
    refine ⟨(h.realizedCrit_of_lt hlt).symm ▸ h.cantorMooreQuotient_piNegTwo_mem_Ioo hlt,
      mapsTo_realizedEDLM_Icc kNeg kPos,
      h.continuousOn_left_realizedEDLM_of_lt hlt,
      h.strictAntiOn_left_realizedEDLM_of_lt hlt,
      h.continuousOn_right_realizedEDLM_of_lt hlt,
      h.strictAntiOn_right_realizedEDLM_of_lt hlt,
      h.realizedEDLM_zero, h.realizedEDLM_one, ?_⟩
    rw [h.limLeft_realizedEDLM_of_lt hlt, h.limRight_realizedEDLM_of_lt hlt]
    exact h.cantorMooreQuotient_automatic_jump hlt

private noncomputable def symAffineStep (s : Sym) (x : ℝ) : ℝ :=
  match s with
  | .one => 1 - 2 * x
  | .two => 2 - 2 * x

private theorem symAffineStep_piNegTwo (u : ℕ → Sym) :
    symAffineStep (u 0) (piNegTwo u) = piNegTwo (shift 1 u) := by
  have hrec := piNegTwo_eq_head_shift u
  rcases Sym.eq_one_or_eq_two (u 0) with h0 | h0 <;>
    simp [symAffineStep, h0] at hrec ⊢ <;> linarith

private theorem symAffineStep_sub_piNegTwo (u : ℕ → Sym) (x : ℝ) :
    symAffineStep (u 0) x - piNegTwo (shift 1 u) = 2 * (piNegTwo u - x) := by
  rw [← symAffineStep_piNegTwo u]
  rcases Sym.eq_one_or_eq_two (u 0) with h0 | h0 <;>
    simp [symAffineStep, h0] <;> ring

private theorem shift_even_odd_ne_extremal {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    ∀ m : ℕ,
      (shift (2 * m) kNeg ≠ eZero ∧ shift (2 * m + 1) kNeg ≠ eOne) ∧
        (shift (2 * m) kPos ≠ eOne ∧ shift (2 * m + 1) kPos ≠ eZero) := by
  intro m
  induction m with
  | zero =>
    have hkN_ne0 : kNeg ≠ eZero := fun he ↦ h.piNegTwo_kNeg_pos.ne' (he ▸ piNegTwo_eZero)
    have hkP_ne1 : kPos ≠ eOne := fun he ↦ h.piNegTwo_kPos_lt_one.ne (he ▸ piNegTwo_eOne)
    refine ⟨⟨by simpa using hkN_ne0, fun he1 ↦ ?_⟩, ⟨by simpa using hkP_ne1, fun he0 ↦ ?_⟩⟩
    · simp only [mul_zero, zero_add] at he1
      have hkN_eq : kNeg = consSym .one eOne := by
        rw [← consSym_head_shift_one kNeg, h.1, he1]
      exact hkN_ne0 (hkN_eq.trans eZero_eq_consSym.symm)
    · simp only [mul_zero, zero_add] at he0
      have hkP_eq : kPos = consSym .two eZero := by
        rw [← consSym_head_shift_one kPos, h.2.1, he0]
      exact hkP_ne1 (hkP_eq.trans eOne_eq_consSym.symm)
  | succ m ih =>
    have hkN_ev : shift (2 * (m + 1)) kNeg ≠ eZero := by
      intro he0
      let u := shift (2 * m + 1) kNeg
      have hu1 : shift 1 u = eZero := by
        dsimp [u]; rw [← shift_add]; simpa [Nat.mul_succ] using he0
      rcases Sym.eq_one_or_eq_two (u 0) with hu0 | hu0
      · have hu_ell : u = ellZero := by
          rw [← consSym_head_shift_one u, hu0, hu1, ellZero_def]
        have hnot : ¬ inAltIco kNeg kPos u := (h.2.2.2 m).2.2.1
        rw [hu_ell] at hnot
        exact hnot ⟨altLe_ellZero_of_head_one h.1, altLt_of_head_one_two ellZero_zero h.2.1⟩
      · have hu_e1 : u = eOne := by
          rw [← consSym_head_shift_one u, hu0, hu1, ← eOne_eq_consSym]
        exact ih.1.2 hu_e1
    have hkN_od : shift (2 * (m + 1) + 1) kNeg ≠ eOne := by
      intro he1
      let v := shift (2 * (m + 1)) kNeg
      have hv1 : shift 1 v = eOne := by
        dsimp [v]; rwa [← shift_add]
      rcases Sym.eq_one_or_eq_two (v 0) with hv0 | hv0
      · have hv_e0 : v = eZero := by
          rw [← consSym_head_shift_one v, hv0, hv1, ← eZero_eq_consSym]
        exact hkN_ev hv_e0
      · have hv_r0 : v = rZero := by
          rw [← consSym_head_shift_one v, hv0, hv1, rZero_def]
        have hnot : ¬ inAltIoc kNeg kPos v := (h.2.2.2 (m + 1)).1
        rw [hv_r0] at hnot
        exact hnot ⟨altLt_of_head_one_two h.1 rZero_zero, altLe_rZero_of_head_two h.2.1⟩
    have hkP_ev : shift (2 * (m + 1)) kPos ≠ eOne := by
      intro he1
      let u := shift (2 * m + 1) kPos
      have hu1 : shift 1 u = eOne := by
        dsimp [u]; rw [← shift_add]; simpa [Nat.mul_succ] using he1
      rcases Sym.eq_one_or_eq_two (u 0) with hu0 | hu0
      · have hu_e0 : u = eZero := by
          rw [← consSym_head_shift_one u, hu0, hu1, ← eZero_eq_consSym]
        exact ih.2.2 hu_e0
      · have hu_r0 : u = rZero := by
          rw [← consSym_head_shift_one u, hu0, hu1, rZero_def]
        have hnot : ¬ inAltIoc kNeg kPos u := (h.2.2.2 m).2.2.2
        rw [hu_r0] at hnot
        exact hnot ⟨altLt_of_head_one_two h.1 rZero_zero, altLe_rZero_of_head_two h.2.1⟩
    have hkP_od : shift (2 * (m + 1) + 1) kPos ≠ eZero := by
      intro he0
      let v := shift (2 * (m + 1)) kPos
      have hv1 : shift 1 v = eZero := by
        dsimp [v]; rwa [← shift_add]
      rcases Sym.eq_one_or_eq_two (v 0) with hv0 | hv0
      · have hv_ell : v = ellZero := by
          rw [← consSym_head_shift_one v, hv0, hv1, ellZero_def]
        have hnot : ¬ inAltIco kNeg kPos v := (h.2.2.2 (m + 1)).2.1
        rw [hv_ell] at hnot
        exact hnot ⟨altLe_ellZero_of_head_one h.1, altLt_of_head_one_two ellZero_zero h.2.1⟩
      · have hv_e1 : v = eOne := by
          rw [← consSym_head_shift_one v, hv0, hv1, ← eOne_eq_consSym]
        exact hkP_ev hv_e1
    exact ⟨⟨hkN_ev, hkN_od⟩, ⟨hkP_ev, hkP_od⟩⟩

private theorem leftApproach_step {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {u : ℕ → Sym} (hu : u ∈ omegaSpace kNeg kPos) (hne0 : u ≠ eZero)
    (hnot : ¬ inAltIoc kNeg kPos u) :
    ∃ δ₀ > 0, 0 ≤ piNegTwo u - δ₀ ∧
      ∀ x ∈ Ioo (piNegTwo u - δ₀) (piNegTwo u),
        itinerary (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos)
            (cantorMooreQuotient kNeg kPos x) 0 = u 0 ∧
          realizedEDLM kNeg kPos (cantorMooreQuotient kNeg kPos x) =
            cantorMooreQuotient kNeg kPos (symAffineStep (u 0) x) := by
  have hc_eq := h.realizedCrit_of_lt hlt
  have hor : altLe u kNeg ∨ altLt kPos u := by
    rw [inAltIoc_iff, not_and_or, not_altLt_iff_altLe, not_altLe_iff_altLt] at hnot
    exact hnot
  rcases hor with hle | hgt
  · have hu0 : u 0 = .one := by
      rcases Sym.eq_one_or_eq_two (u 0) with h1 | h2
      · exact h1
      · exact (not_altLt_iff_altLe.mpr hle (altLt_of_head_one_two h.1 h2)).elim
    have hpos : 0 < piNegTwo u :=
      lt_of_le_of_ne (piNegTwo_nonneg u) fun h0 ↦ hne0 (piNegTwo_eq_zero_iff.mp h0.symm)
    have hleA : piNegTwo u ≤ piNegTwo kNeg := piNegTwo_mono hle
    refine ⟨piNegTwo u, hpos, by linarith, fun x hx ↦ ?_⟩
    have hxIco : x ∈ Ico 0 (piNegTwo kNeg) :=
      ⟨by linarith [hx.1], hx.2.trans_le hleA⟩
    have hQx_lt : cantorMooreQuotient kNeg kPos x < realizedCrit kNeg kPos :=
      hc_eq ▸ (cantorMooreQuotient_mem_Ico_crit h hlt hxIco).2
    refine ⟨(itinerary_zero_eq_one_iff.mpr hQx_lt).trans hu0.symm, ?_⟩
    rw [hu0, symAffineStep]
    exact h.realizedEDLM_cantorMooreQuotient_left hlt hxIco
  · have hu0 : u 0 = .two := by
      rcases Sym.eq_one_or_eq_two (u 0) with h1 | h2
      · exact (altLt_asymm hgt (altLt_of_head_one_two h1 h.2.1)).elim
      · exact h2
    have hgtB : piNegTwo kPos < piNegTwo u :=
      (h.altLt_iff_piNegTwo_lt hlt h.isWeakAdmissible.2 hu).mp hgt
    refine ⟨piNegTwo u - piNegTwo kPos, sub_pos.mpr hgtB,
      by linarith [piNegTwo_nonneg kPos], fun x hx ↦ ?_⟩
    have hxIoc : x ∈ Ioc (piNegTwo kPos) 1 :=
      ⟨by linarith [hx.1], hx.2.le.trans (piNegTwo_le_one u)⟩
    have hQx_gt : realizedCrit kNeg kPos < cantorMooreQuotient kNeg kPos x :=
      hc_eq ▸ (cantorMooreQuotient_mem_Ioc_crit h hlt hxIoc).1
    refine ⟨(itinerary_zero_eq_two_iff.mpr hQx_gt.le).trans hu0.symm, ?_⟩
    rw [hu0, symAffineStep]
    exact h.realizedEDLM_cantorMooreQuotient_right hlt hxIoc

private theorem rightApproach_step {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos)
    {u : ℕ → Sym} (hu : u ∈ omegaSpace kNeg kPos) (hne1 : u ≠ eOne)
    (hnot : ¬ inAltIco kNeg kPos u) :
    ∃ δ₀ > 0, piNegTwo u + δ₀ ≤ 1 ∧
      ∀ x ∈ Ioo (piNegTwo u) (piNegTwo u + δ₀),
        itinerary (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos)
            (cantorMooreQuotient kNeg kPos x) 0 = u 0 ∧
          realizedEDLM kNeg kPos (cantorMooreQuotient kNeg kPos x) =
            cantorMooreQuotient kNeg kPos (symAffineStep (u 0) x) := by
  have hc_eq := h.realizedCrit_of_lt hlt
  have hor : altLt u kNeg ∨ altLe kPos u := by
    rw [inAltIco_iff, not_and_or, not_altLe_iff_altLt, not_altLt_iff_altLe] at hnot
    exact hnot
  rcases hor with hlt_k | hge_k
  · have hu0 : u 0 = .one := by
      rcases Sym.eq_one_or_eq_two (u 0) with h1 | h2
      · exact h1
      · exact (altLt_asymm hlt_k (altLt_of_head_one_two h.1 h2)).elim
    have hltA : piNegTwo u < piNegTwo kNeg :=
      (h.altLt_iff_piNegTwo_lt hlt hu h.isWeakAdmissible.1).mp hlt_k
    refine ⟨piNegTwo kNeg - piNegTwo u, sub_pos.mpr hltA,
      by linarith [piNegTwo_le_one kNeg], fun x hx ↦ ?_⟩
    have hxIco : x ∈ Ico 0 (piNegTwo kNeg) :=
      ⟨(piNegTwo_nonneg u).trans hx.1.le, by linarith [hx.2]⟩
    have hQx_lt : cantorMooreQuotient kNeg kPos x < realizedCrit kNeg kPos :=
      hc_eq ▸ (cantorMooreQuotient_mem_Ico_crit h hlt hxIco).2
    refine ⟨(itinerary_zero_eq_one_iff.mpr hQx_lt).trans hu0.symm, ?_⟩
    rw [hu0, symAffineStep]
    exact h.realizedEDLM_cantorMooreQuotient_left hlt hxIco
  · have hu0 : u 0 = .two := by
      rcases Sym.eq_one_or_eq_two (u 0) with h1 | h2
      · exact (not_altLt_iff_altLe.mpr hge_k (altLt_of_head_one_two h1 h.2.1)).elim
      · exact h2
    have hlt1 : piNegTwo u < 1 :=
      lt_of_le_of_ne (piNegTwo_le_one u) fun h1 ↦ hne1 (piNegTwo_eq_one_iff.mp h1)
    have hgeB : piNegTwo kPos ≤ piNegTwo u := piNegTwo_mono hge_k
    refine ⟨1 - piNegTwo u, sub_pos.mpr hlt1, by linarith, fun x hx ↦ ?_⟩
    have hxIoc : x ∈ Ioc (piNegTwo kPos) 1 :=
      ⟨hgeB.trans_lt hx.1, by linarith [hx.2]⟩
    have hQx_gt : realizedCrit kNeg kPos < cantorMooreQuotient kNeg kPos x :=
      hc_eq ▸ (cantorMooreQuotient_mem_Ioc_crit h hlt hxIoc).1
    refine ⟨(itinerary_zero_eq_two_iff.mpr hQx_gt.le).trans hu0.symm, ?_⟩
    rw [hu0, symAffineStep]
    exact h.realizedEDLM_cantorMooreQuotient_right hlt hxIoc

private theorem prefix_itinerary_cantorMooreQuotient_shifts {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    ∀ N : ℕ, ∀ m : ℕ,
      (∃ δ > 0, 0 ≤ piNegTwo (shift (2 * m) kNeg) - δ ∧
        ∀ x ∈ Ioo (piNegTwo (shift (2 * m) kNeg) - δ) (piNegTwo (shift (2 * m) kNeg)),
          ∀ i < N,
            itinerary (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos)
              (cantorMooreQuotient kNeg kPos x) i = shift (2 * m) kNeg i) ∧
      (∃ δ > 0, piNegTwo (shift (2 * m + 1) kNeg) + δ ≤ 1 ∧
        ∀ x ∈ Ioo (piNegTwo (shift (2 * m + 1) kNeg)) (piNegTwo (shift (2 * m + 1) kNeg) + δ),
          ∀ i < N,
            itinerary (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos)
              (cantorMooreQuotient kNeg kPos x) i = shift (2 * m + 1) kNeg i) ∧
      (∃ δ > 0, piNegTwo (shift (2 * m) kPos) + δ ≤ 1 ∧
        ∀ x ∈ Ioo (piNegTwo (shift (2 * m) kPos)) (piNegTwo (shift (2 * m) kPos) + δ),
          ∀ i < N,
            itinerary (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos)
              (cantorMooreQuotient kNeg kPos x) i = shift (2 * m) kPos i) ∧
      (∃ δ > 0, 0 ≤ piNegTwo (shift (2 * m + 1) kPos) - δ ∧
        ∀ x ∈ Ioo (piNegTwo (shift (2 * m + 1) kPos) - δ) (piNegTwo (shift (2 * m + 1) kPos)),
          ∀ i < N,
            itinerary (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos)
              (cantorMooreQuotient kNeg kPos x) i = shift (2 * m + 1) kPos i)
  | 0, m => by
    have hex := shift_even_odd_ne_extremal h m
    have hp1 : 0 < piNegTwo (shift (2 * m) kNeg) :=
      lt_of_le_of_ne (piNegTwo_nonneg _) fun h0 ↦ hex.1.1 (piNegTwo_eq_zero_iff.mp h0.symm)
    have hp2 : piNegTwo (shift (2 * m + 1) kNeg) < 1 :=
      lt_of_le_of_ne (piNegTwo_le_one _) fun h1 ↦ hex.1.2 (piNegTwo_eq_one_iff.mp h1)
    have hp3 : piNegTwo (shift (2 * m) kPos) < 1 :=
      lt_of_le_of_ne (piNegTwo_le_one _) fun h1 ↦ hex.2.1 (piNegTwo_eq_one_iff.mp h1)
    have hp4 : 0 < piNegTwo (shift (2 * m + 1) kPos) :=
      lt_of_le_of_ne (piNegTwo_nonneg _) fun h0 ↦ hex.2.2 (piNegTwo_eq_zero_iff.mp h0.symm)
    exact ⟨⟨_, hp1, by linarith, fun _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩,
      ⟨1 - _, sub_pos.mpr hp2, by linarith, fun _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩,
      ⟨1 - _, sub_pos.mpr hp3, by linarith, fun _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩,
      ⟨_, hp4, by linarith, fun _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩⟩
  | N + 1, m => by
    have hex := shift_even_odd_ne_extremal h
    have hW := h.isWeakAdmissible
    refine ⟨?_, ?_, ?_, ?_⟩
    · let u := shift (2 * m) kNeg
      obtain ⟨δ₀, hδ₀, hbd₀, hstep⟩ := leftApproach_step h hlt
        (mapsTo_shift_omegaSpace _ _ (2 * m) hW.1) (hex m).1.1 (h.2.2.2 m).1
      obtain ⟨δ₁, hδ₁, _, hih⟩ :=
        (prefix_itinerary_cantorMooreQuotient_shifts h hlt N m).2.1
      let δ := min δ₀ (δ₁ / 2)
      refine ⟨δ, lt_min hδ₀ (half_pos hδ₁), by linarith [min_le_left δ₀ (δ₁ / 2)],
        fun x hx i hi ↦ ?_⟩
      have hx₀ : x ∈ Ioo (piNegTwo u - δ₀) (piNegTwo u) :=
        ⟨by linarith [hx.1, min_le_left δ₀ (δ₁ / 2)], hx.2⟩
      obtain ⟨h0, hfQ⟩ := hstep x hx₀
      cases i with
      | zero => exact h0
      | succ k =>
        have hdiff := symAffineStep_sub_piNegTwo u x
        have hshift_u : shift 1 u = shift (2 * m + 1) kNeg := by
          dsimp [u]; rw [← shift_add]
        have hz : symAffineStep (u 0) x ∈
            Ioo (piNegTwo (shift (2 * m + 1) kNeg))
              (piNegTwo (shift (2 * m + 1) kNeg) + δ₁) := by
          rw [← hshift_u]
          exact ⟨by linarith [hx.2], by linarith [hx.1, min_le_right δ₀ (δ₁ / 2)]⟩
        have hk := hih (symAffineStep (u 0) x) hz k (Nat.lt_of_succ_lt_succ hi)
        rw [← hfQ, ← shift_one_itinerary, shift_apply, add_comm 1 k] at hk
        rw [hk, ← hshift_u, shift_apply, add_comm 1 k]
    · let u := shift (2 * m + 1) kNeg
      obtain ⟨δ₀, hδ₀, hbd₀, hstep⟩ := rightApproach_step h hlt
        (mapsTo_shift_omegaSpace _ _ (2 * m + 1) hW.1) (hex m).1.2 (h.2.2.2 m).2.2.1
      obtain ⟨δ₁, hδ₁, _, hih⟩ :=
        (prefix_itinerary_cantorMooreQuotient_shifts h hlt N (m + 1)).1
      let δ := min δ₀ (δ₁ / 2)
      refine ⟨δ, lt_min hδ₀ (half_pos hδ₁), by linarith [min_le_left δ₀ (δ₁ / 2)],
        fun x hx i hi ↦ ?_⟩
      have hx₀ : x ∈ Ioo (piNegTwo u) (piNegTwo u + δ₀) :=
        ⟨hx.1, by linarith [hx.2, min_le_left δ₀ (δ₁ / 2)]⟩
      obtain ⟨h0, hfQ⟩ := hstep x hx₀
      cases i with
      | zero => exact h0
      | succ k =>
        have hdiff := symAffineStep_sub_piNegTwo u x
        have hshift_u : shift 1 u = shift (2 * (m + 1)) kNeg := by
          dsimp [u]; rw [← shift_add, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
        have hz : symAffineStep (u 0) x ∈
            Ioo (piNegTwo (shift (2 * (m + 1)) kNeg) - δ₁)
              (piNegTwo (shift (2 * (m + 1)) kNeg)) := by
          rw [← hshift_u]
          exact ⟨by linarith [hx.2, min_le_right δ₀ (δ₁ / 2)], by linarith [hx.1]⟩
        have hk := hih (symAffineStep (u 0) x) hz k (Nat.lt_of_succ_lt_succ hi)
        rw [← hfQ, ← shift_one_itinerary, shift_apply, add_comm 1 k] at hk
        rw [hk, ← hshift_u, shift_apply, add_comm 1 k]
    · let u := shift (2 * m) kPos
      obtain ⟨δ₀, hδ₀, hbd₀, hstep⟩ := rightApproach_step h hlt
        (mapsTo_shift_omegaSpace _ _ (2 * m) hW.2) (hex m).2.1 (h.2.2.2 m).2.1
      obtain ⟨δ₁, hδ₁, _, hih⟩ :=
        (prefix_itinerary_cantorMooreQuotient_shifts h hlt N m).2.2.2
      let δ := min δ₀ (δ₁ / 2)
      refine ⟨δ, lt_min hδ₀ (half_pos hδ₁), by linarith [min_le_left δ₀ (δ₁ / 2)],
        fun x hx i hi ↦ ?_⟩
      have hx₀ : x ∈ Ioo (piNegTwo u) (piNegTwo u + δ₀) :=
        ⟨hx.1, by linarith [hx.2, min_le_left δ₀ (δ₁ / 2)]⟩
      obtain ⟨h0, hfQ⟩ := hstep x hx₀
      cases i with
      | zero => exact h0
      | succ k =>
        have hdiff := symAffineStep_sub_piNegTwo u x
        have hshift_u : shift 1 u = shift (2 * m + 1) kPos := by
          dsimp [u]; rw [← shift_add]
        have hz : symAffineStep (u 0) x ∈
            Ioo (piNegTwo (shift (2 * m + 1) kPos) - δ₁)
              (piNegTwo (shift (2 * m + 1) kPos)) := by
          rw [← hshift_u]
          exact ⟨by linarith [hx.2, min_le_right δ₀ (δ₁ / 2)], by linarith [hx.1]⟩
        have hk := hih (symAffineStep (u 0) x) hz k (Nat.lt_of_succ_lt_succ hi)
        rw [← hfQ, ← shift_one_itinerary, shift_apply, add_comm 1 k] at hk
        rw [hk, ← hshift_u, shift_apply, add_comm 1 k]
    · let u := shift (2 * m + 1) kPos
      obtain ⟨δ₀, hδ₀, hbd₀, hstep⟩ := leftApproach_step h hlt
        (mapsTo_shift_omegaSpace _ _ (2 * m + 1) hW.2) (hex m).2.2 (h.2.2.2 m).2.2.2
      obtain ⟨δ₁, hδ₁, _, hih⟩ :=
        (prefix_itinerary_cantorMooreQuotient_shifts h hlt N (m + 1)).2.2.1
      let δ := min δ₀ (δ₁ / 2)
      refine ⟨δ, lt_min hδ₀ (half_pos hδ₁), by linarith [min_le_left δ₀ (δ₁ / 2)],
        fun x hx i hi ↦ ?_⟩
      have hx₀ : x ∈ Ioo (piNegTwo u - δ₀) (piNegTwo u) :=
        ⟨by linarith [hx.1, min_le_left δ₀ (δ₁ / 2)], hx.2⟩
      obtain ⟨h0, hfQ⟩ := hstep x hx₀
      cases i with
      | zero => exact h0
      | succ k =>
        have hdiff := symAffineStep_sub_piNegTwo u x
        have hshift_u : shift 1 u = shift (2 * (m + 1)) kPos := by
          dsimp [u]; rw [← shift_add, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
        have hz : symAffineStep (u 0) x ∈
            Ioo (piNegTwo (shift (2 * (m + 1)) kPos))
              (piNegTwo (shift (2 * (m + 1)) kPos) + δ₁) := by
          rw [← hshift_u]
          exact ⟨by linarith [hx.2], by linarith [hx.1, min_le_right δ₀ (δ₁ / 2)]⟩
        have hk := hih (symAffineStep (u 0) x) hz k (Nat.lt_of_succ_lt_succ hi)
        rw [← hfQ, ← shift_one_itinerary, shift_apply, add_comm 1 k] at hk
        rw [hk, ← hshift_u, shift_apply, add_comm 1 k]

/-- For every decreasing-admissible pair $(k_-, k_+)$, the lower kneading invariant of
`realizedEDLM kNeg kPos` at `realizedCrit kNeg kPos` is $k_-$. -/
theorem IsDecreasingAdmissible.kneadingNeg_realizedEDLM {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    kneadingNeg (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) = kNeg := by
  by_cases heq : kNeg = ellZero ∧ kPos = rZero
  · rcases heq with ⟨rfl, rfl⟩
    rw [realizedEDLM_ellZero_rZero, realizedCrit_ellZero_rZero, kneadingNeg_negDoublingMap]
  · have hlt := h.piNegTwo_lt_iff_ne_ellZero_rZero.mpr heq
    have hDLM := h.isDecreasingLorenzMap_realizedEDLM
    have hc_eq := h.realizedCrit_of_lt hlt
    ext i
    have htend : Tendsto
        (fun y ↦ itinerary (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) y i)
        (𝓝[<] (realizedCrit kNeg kPos))
        (𝓝 (kneadingNeg (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) i)) :=
      (continuous_apply i).tendsto _ |>.comp
        (hDLM.tendsto_itinerary_nhdsLT ⟨hDLM.c_pos, hDLM.c_lt_one.le⟩)
    obtain ⟨δ, hδ, hbd, hpref⟩ :=
      (prefix_itinerary_cantorMooreQuotient_shifts h hlt (i + 1) 0).1
    simp only [mul_zero, shift_zero] at hbd hpref
    have hQ_lt : cantorMooreQuotient kNeg kPos (piNegTwo kNeg - δ) <
        realizedCrit kNeg kPos := by
      rw [hc_eq]
      exact (cantorMooreQuotient_mem_Ico_crit h hlt ⟨hbd, by linarith⟩).2
    have hev : ∀ᶠ y in 𝓝[<] (realizedCrit kNeg kPos),
        itinerary (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) y i = kNeg i := by
      filter_upwards [Ioo_mem_nhdsLT hQ_lt] with y hy
      have hy_Ico : y ∈ Ico 0 (cantorMooreQuotient kNeg kPos (piNegTwo kNeg)) :=
        ⟨(cantorMooreQuotient_mem_Icc kNeg kPos _).1.trans hy.1.le, hc_eq ▸ hy.2⟩
      obtain ⟨hx₀, hQx₀⟩ := csInf_left_fiber_spec h hlt hy_Ico
      have hx₀_gt : piNegTwo kNeg - δ <
          sInf (Icc 0 (piNegTwo kNeg) ∩ cantorMooreQuotient kNeg kPos ⁻¹' {y}) := by
        by_contra! hle
        exact hy.1.not_ge (hQx₀ ▸ monotone_cantorMooreQuotient kNeg kPos hle)
      rw [← hQx₀]
      exact hpref _ ⟨hx₀_gt, hx₀.2⟩ i (Nat.lt_succ_self i)
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- For every decreasing-admissible pair $(k_-, k_+)$, the upper kneading invariant of
`realizedEDLM kNeg kPos` at `realizedCrit kNeg kPos` is $k_+$. -/
theorem IsDecreasingAdmissible.kneadingPos_realizedEDLM {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    kneadingPos (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) = kPos := by
  by_cases heq : kNeg = ellZero ∧ kPos = rZero
  · rcases heq with ⟨rfl, rfl⟩
    rw [realizedEDLM_ellZero_rZero, realizedCrit_ellZero_rZero, kneadingPos_negDoublingMap]
  · have hlt := h.piNegTwo_lt_iff_ne_ellZero_rZero.mpr heq
    have hDLM := h.isDecreasingLorenzMap_realizedEDLM
    have hc_eqA := h.realizedCrit_of_lt hlt
    ext i
    have htend : Tendsto
        (fun y ↦ itinerary (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) y i)
        (𝓝[>] (realizedCrit kNeg kPos))
        (𝓝 (kneadingPos (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) i)) :=
      (continuous_apply i).tendsto _ |>.comp
        (hDLM.tendsto_itinerary_nhdsGT ⟨hDLM.c_pos.le, hDLM.c_lt_one⟩)
    obtain ⟨δ, hδ, hbd, hpref⟩ :=
      (prefix_itinerary_cantorMooreQuotient_shifts h hlt (i + 1) 0).2.2.1
    simp only [mul_zero, shift_zero] at hbd hpref
    have hQ_gt : realizedCrit kNeg kPos <
        cantorMooreQuotient kNeg kPos (piNegTwo kPos + δ) := by
      rw [hc_eqA]
      exact (cantorMooreQuotient_mem_Ioc_crit h hlt ⟨by linarith, hbd⟩).1
    have hev : ∀ᶠ y in 𝓝[>] (realizedCrit kNeg kPos),
        itinerary (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) y i = kPos i := by
      filter_upwards [Ioo_mem_nhdsGT hQ_gt] with y hy
      have hy_Ioc : y ∈ Ioc (cantorMooreQuotient kNeg kPos (piNegTwo kNeg)) 1 :=
        ⟨hc_eqA ▸ hy.1, hy.2.le.trans (cantorMooreQuotient_mem_Icc kNeg kPos _).2⟩
      obtain ⟨hx₀, hQx₀⟩ := csSup_right_fiber_spec h hlt hy_Ioc
      have hx₀_lt : sSup (Icc (piNegTwo kPos) 1 ∩ cantorMooreQuotient kNeg kPos ⁻¹' {y}) <
          piNegTwo kPos + δ := by
        by_contra! hle
        exact hy.2.not_ge (hQx₀ ▸ monotone_cantorMooreQuotient kNeg kPos hle)
      rw [← hQx₀]
      exact hpref _ ⟨hx₀.1, hx₀_lt⟩ i (Nat.lt_succ_self i)
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- For every decreasing-admissible pair $(k_-, k_+)$, the kneading space of
`realizedEDLM kNeg kPos` equals $\Omega(k_-, k_+)$. -/
theorem IsDecreasingAdmissible.kneadingSpace_realizedEDLM {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    kneadingSpace (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) = omegaSpace kNeg kPos := by
  rw [h.isDecreasingLorenzMap_realizedEDLM.kneadingSpace_eq_omegaSpace,
    h.kneadingNeg_realizedEDLM, h.kneadingPos_realizedEDLM]

/-! ### 3. Topological expansivity and full EDLM realization -/

private theorem exists_iterate_eq_crit_of_mNegTwo_mem_circleIoo {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) (hlt : piNegTwo kNeg < piNegTwo kPos) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ Icc (0 : ℝ) 1 →
      mNegTwo^[n] (x : UnitAddCircle) ∈ Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos) →
      ∃ k ≤ n,
        (realizedEDLM kNeg kPos)^[k] (cantorMooreQuotient kNeg kPos x) =
          realizedCrit kNeg kPos
  | 0, x, hx, hmem => by
    obtain ⟨t, htIoo, ht_coe⟩ :=
      (Dynamics.mem_circleIoo_iff (piNegTwo kNeg) (piNegTwo kPos) (x : UnitAddCircle)).mp hmem
    have ht01 : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨h.piNegTwo_kNeg_pos.trans htIoo.1, htIoo.2.trans h.piNegTwo_kPos_lt_one⟩
    have hxt : x = t := (coe_eq_coe_iff_of_mem_Icc_of_mem_Ioo hx ht01).mp ht_coe.symm
    have hQx : cantorMooreQuotient kNeg kPos x = realizedCrit kNeg kPos := by
      rw [h.realizedCrit_of_lt hlt]
      have hpre : x ∈ Icc (0 : ℝ) 1 ∩
          cantorMooreQuotient kNeg kPos ⁻¹' {cantorMooreQuotient kNeg kPos (piNegTwo kNeg)} := by
        rw [h.inter_preimage_cantorMooreQuotient_piNegTwo hlt, hxt]
        exact ⟨htIoo.1.le, htIoo.2.le⟩
      exact hpre.2
    exact ⟨0, le_rfl, hQx⟩
  | n + 1, x, hx, hmem => by
    by_cases hxA : x < piNegTwo kNeg
    · let x' : ℝ := 1 - 2 * x
      have hx'01 : x' ∈ Icc (0 : ℝ) 1 :=
        ⟨by dsimp [x']; linarith [hxA, h.piNegTwo_kNeg_le_half], by dsimp [x']; linarith [hx.1]⟩
      have hcoe' : (x' : UnitAddCircle) = mNegTwo (x : UnitAddCircle) := by
        rw [mNegTwo_coe]
        change ((1 - 2 * x : ℝ) : UnitAddCircle) = ((-2 * x : ℝ) : UnitAddCircle)
        have h1 : (1 - 2 * x : ℝ) = -2 * x - (-1 : ℤ) := by push_cast; ring
        rw [h1, UnitAddCircle.coe_sub_int]
      have hmem' : mNegTwo^[n] (x' : UnitAddCircle) ∈
          Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos) := by
        rwa [hcoe', ← Function.iterate_succ_apply]
      obtain ⟨k, hkn, hfk⟩ :=
        exists_iterate_eq_crit_of_mNegTwo_mem_circleIoo h hlt n hx'01 hmem'
      refine ⟨k + 1, Nat.succ_le_succ hkn, ?_⟩
      rw [Function.iterate_succ_apply,
        h.realizedEDLM_cantorMooreQuotient_left hlt ⟨hx.1, hxA⟩]
      exact hfk
    · by_cases hxB : piNegTwo kPos < x
      · let x' : ℝ := 2 - 2 * x
        have hx'01 : x' ∈ Icc (0 : ℝ) 1 :=
          ⟨by dsimp [x']; linarith [hx.2], by dsimp [x']; linarith [hxB, h.half_le_piNegTwo_kPos]⟩
        have hcoe' : (x' : UnitAddCircle) = mNegTwo (x : UnitAddCircle) := by
          rw [mNegTwo_coe]
          change ((2 - 2 * x : ℝ) : UnitAddCircle) = ((-2 * x : ℝ) : UnitAddCircle)
          have h2 : (2 - 2 * x : ℝ) = -2 * x - (-2 : ℤ) := by push_cast; ring
          rw [h2, UnitAddCircle.coe_sub_int]
        have hmem' : mNegTwo^[n] (x' : UnitAddCircle) ∈
            Dynamics.circleIoo (piNegTwo kNeg) (piNegTwo kPos) := by
          rwa [hcoe', ← Function.iterate_succ_apply]
        obtain ⟨k, hkn, hfk⟩ :=
          exists_iterate_eq_crit_of_mNegTwo_mem_circleIoo h hlt n hx'01 hmem'
        refine ⟨k + 1, Nat.succ_le_succ hkn, ?_⟩
        rw [Function.iterate_succ_apply,
          h.realizedEDLM_cantorMooreQuotient_right hlt ⟨hxB, hx.2⟩]
        exact hfk
      · have hQx : cantorMooreQuotient kNeg kPos x = realizedCrit kNeg kPos := by
          rw [h.realizedCrit_of_lt hlt]
          have hpre : x ∈ Icc (0 : ℝ) 1 ∩
              cantorMooreQuotient kNeg kPos ⁻¹'
                {cantorMooreQuotient kNeg kPos (piNegTwo kNeg)} := by
            rw [h.inter_preimage_cantorMooreQuotient_piNegTwo hlt]
            exact ⟨not_lt.mp hxA, not_lt.mp hxB⟩
          exact hpre.2
        exact ⟨0, Nat.zero_le _, hQx⟩

/-- For every decreasing-admissible pair $(k_-, k_+)$ (including the full pair $(\ell_0, r_0)$),
`realizedEDLM kNeg kPos` is a topologically expansive decreasing Lorenz map with critical point
`realizedCrit kNeg kPos`. -/
theorem IsDecreasingAdmissible.isExpansiveDecreasingLorenzMap_realizedEDLM {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    IsExpansiveDecreasingLorenzMap (realizedEDLM kNeg kPos) (realizedCrit kNeg kPos) := by
  by_cases heq : kNeg = ellZero ∧ kPos = rZero
  · rcases heq with ⟨rfl, rfl⟩
    rw [realizedEDLM_ellZero_rZero, realizedCrit_ellZero_rZero]
    exact isExpansiveDecreasingLorenzMap_negDoublingMap
  · have hlt := h.piNegTwo_lt_iff_ne_ellZero_rZero.mpr heq
    refine isExpansiveDecreasingLorenzMap_iff_inter_Ioo.mpr
      ⟨h.isDecreasingLorenzMap_realizedEDLM, fun α β hα hαβ hβ ↦ ?_⟩
    obtain ⟨M, hM, hMsub⟩ :=
      h.exists_maximalCollapsedIntervals_subset_preimage_Ioo hlt hα hαβ hβ
    obtain ⟨n, x, hx01, hxn_arc, hMeq⟩ := hM.1
    have hx_in_M : x ∈ M := by
      rw [hMeq]
      exact subset_closure (mem_connectedComponentIn ⟨hx01, hxn_arc⟩)
    have hQx_Ioo : cantorMooreQuotient kNeg kPos x ∈ Ioo α β := (hMsub hx_in_M).2
    obtain ⟨k, _, hfk⟩ :=
      exists_iterate_eq_crit_of_mNegTwo_mem_circleIoo h hlt n ⟨hx01.1.le, hx01.2.le⟩ hxn_arc
    classical
    have hex : ∃ m : ℕ,
        (realizedEDLM kNeg kPos)^[m] (cantorMooreQuotient kNeg kPos x) =
          realizedCrit kNeg kPos := ⟨k, hfk⟩
    let m₀ := Nat.find hex
    refine ⟨cantorMooreQuotient kNeg kPos x, hQx_Ioo, mem_precriticalSet_iff.mpr ⟨m₀, ?_⟩⟩
    exact ⟨cantorMooreQuotient_mem_Icc kNeg kPos x,
      fun j hj ↦ Nat.find_min hex hj, Nat.find_spec hex⟩

/-- Realization theorem for topologically expansive decreasing Lorenz maps: every
decreasing-admissible pair $(k_-, k_+)$ is realized as the kneading pair of a topologically
expansive decreasing Lorenz map $f$ with critical point $c \in (0, 1)$ and
$\Omega(f) = \Omega(k_-, k_+)$. -/
theorem exists_edlm_of_isDecreasingAdmissible {kNeg kPos : ℕ → Sym}
    (h : IsDecreasingAdmissible kNeg kPos) :
    ∃ (f : ℝ → ℝ) (c : ℝ),
      IsExpansiveDecreasingLorenzMap f c ∧
        kneadingNeg f c = kNeg ∧
        kneadingPos f c = kPos ∧
        kneadingSpace f c = omegaSpace kNeg kPos :=
  ⟨realizedEDLM kNeg kPos, realizedCrit kNeg kPos,
    h.isExpansiveDecreasingLorenzMap_realizedEDLM,
    h.kneadingNeg_realizedEDLM, h.kneadingPos_realizedEDLM, h.kneadingSpace_realizedEDLM⟩

/-- Non-vacuity benchmark: `realizedEDLM` on the non-full decreasing-admissible pair
$(\ell_0, 2\ell_0)$ is a topologically expansive decreasing Lorenz map with kneading invariants
$(\ell_0, 2\ell_0)$. -/
theorem realizedEDLM_ellZero_consSym_two_ellZero_spec :
    IsExpansiveDecreasingLorenzMap
        (realizedEDLM ellZero (consSym .two ellZero))
        (realizedCrit ellZero (consSym .two ellZero)) ∧
      kneadingNeg
        (realizedEDLM ellZero (consSym .two ellZero))
        (realizedCrit ellZero (consSym .two ellZero)) = ellZero ∧
      kneadingPos
        (realizedEDLM ellZero (consSym .two ellZero))
        (realizedCrit ellZero (consSym .two ellZero)) = consSym .two ellZero := by
  have h := isDecreasingAdmissible_ellZero_consSym_two_ellZero.1
  exact ⟨h.isExpansiveDecreasingLorenzMap_realizedEDLM,
    h.kneadingNeg_realizedEDLM, h.kneadingPos_realizedEDLM⟩

end Papers.arxiv_2610_03327
