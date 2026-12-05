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

public import Papers.arxiv_2610_03327.HoleBifurcation
public import Papers.arxiv_2610_03327.KneadingEntropy

import Mathlib.Data.Set.Countable
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Hole Symbolic Reduction, Completed Survivor Conjugacy, and Parameter Transfer

This module establishes, in Lean with standard axioms, the symbolic and topological-entropy
correspondence between open dynamical systems on topologically expansive decreasing Lorenz maps and
open negative-doubling systems:

1. **Empty-hole entropy identities**: `dlmEntropy` coincides with `symEntropy` of $\Omega(f)$, and
   for every decreasing Lorenz map equals `symEntropy` of $\Omega(k_-(f), k_+(f))$.
2. **Completed survivor itinerary coding**: `completedItinerary` and `completedSubshift` encode
   orbits of $\widetilde{f}_{a, b}$ on $S_f(a, b)$ when $a < b$, yielding a topological conjugacy
   (`completedItineraryHomeomorph`) onto a compact subshift and identifying
   `survivorEntropy f c a b = symEntropy (completedSubshift f c a b)`.
3. **Two-hole symbolic reduction**: for $f \in \mathrm{EDLM}$ with hole $(a, b)$
   ($0 < a \le c \le b < 1$) and boundary sequences $\mathbf{a} = \tau_f(a-)$,
   $\mathbf{b} = \tau_f(b+)$, the negative-base address holes $H_0 = (p_0, q_0)$ and
   $H_1 = (p_1, q_1)$ satisfy $H_0 \subseteq H_1$ and $0 < p_1 \le 1 / 2 \le q_1 < 1$; in all cases
   $h_{\mathrm{top}}(S_f(a, b)) = h_{\mathrm{top}}(\Omega(\mathbf{a}, \mathbf{b}))
   = h_{\mathrm{top}}(S_{-2}(p_1, q_1))$; for $a < b$ both completed subshifts have countable
   symmetric difference with $\Omega(\mathbf{a}, \mathbf{b})$, and for $a < c < b$ both equal
   $\Omega(\mathbf{a}, \mathbf{b})$.
4. **Decreasing Lorenz realization and parameter transfer**: bidirectional correspondence between
   holes of expansive decreasing Lorenz maps and general decreasing Lorenz maps (both exact and via
   `fullWeakAdjustPair`), together with $\Phi_f(x) = \pi_{-2}(\tau_f(x+))$ and entropy transfer.

## Main declarations

* `Papers.arxiv_2610_03327.dlmEntropy_eq_symEntropy`,
  `Papers.arxiv_2610_03327.IsDecreasingLorenzMap.dlmEntropy_eq_symEntropy_omegaSpace`:
  identification of `dlmEntropy` with `symEntropy`.
* `Papers.arxiv_2610_03327.completedItinerary`, `completedSubshift`,
  `IsExpansiveDecreasingLorenzMap.completedItineraryHomeomorph`,
  `IsExpansiveDecreasingLorenzMap.survivorEntropy_eq_symEntropy_completedSubshift`: completed
  survivor coding, topological conjugacy, and entropy preservation.
* `Papers.arxiv_2610_03327.IsExpansiveDecreasingLorenzMap.twoHoles_bounds`,
  `IsExpansiveDecreasingLorenzMap.countable_symmDiff_completedSubshift_omegaSpace`,
  `IsExpansiveDecreasingLorenzMap.completedSubshift_eq_omegaSpace`,
  `IsExpansiveDecreasingLorenzMap.survivorEntropy_eq_symEntropy_and_negDoubling`,
  `IsExpansiveDecreasingLorenzMap.twoHoles_correspondence`: two-hole bounds, countable symmetric
  difference, strict-hole subshift equality, and unconditional entropy identity.
* `Papers.arxiv_2610_03327.exists_dlm_of_edlm_hole`,
  `IsDecreasingLorenzMap.edlm_negDoubling_representation`,
  `exists_dlm_of_edlm_hole_fullWeakAdjustPair`: decreasing Lorenz realization for holes of
  expansive decreasing Lorenz maps and adjusted boundary pairs.
* `Papers.arxiv_2610_03327.paramTransfer`,
  `IsExpansiveDecreasingLorenzMap.mapsTo_paramTransfer`,
  `IsExpansiveDecreasingLorenzMap.survivorEntropy_eq_negDoubling_paramTransfer`: right-endpoint
  parameter transfer $\Phi_f$ and survivor-entropy transfer.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 1.2 and Section 5 proof: `exists_dlm_of_edlm_hole`,
    `IsDecreasingLorenzMap.edlm_negDoubling_representation`.
  - Section 5 (`\label{re-edlm-empty-hole}`, post-proof adjustment remark,
    and `\eqref{eq:edlm-entropy-correspondence}`): `dlmEntropy_eq_symEntropy`,
    `IsDecreasingLorenzMap.dlmEntropy_eq_symEntropy_omegaSpace`, `completedItinerary`,
    `completedSubshift`, `IsExpansiveDecreasingLorenzMap.twoHoles_correspondence`,
    `exists_dlm_of_edlm_hole_fullWeakAdjustPair`, `paramTransfer`,
    `IsExpansiveDecreasingLorenzMap.survivorEntropy_eq_negDoubling_paramTransfer`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology symmDiff

/-! ### 1. Empty-hole entropy identities -/

/-- `dlmEntropy f c` equals the symbolic entropy `symEntropy (kneadingSpace f c)`. -/
theorem dlmEntropy_eq_symEntropy (f : ℝ → ℝ) (c : ℝ) :
    dlmEntropy f c = symEntropy (kneadingSpace f c) := rfl

/-- For every decreasing Lorenz map, `dlmEntropy f c` equals the symbolic entropy of
$\Omega(k_-(f), k_+(f))$. -/
theorem IsDecreasingLorenzMap.dlmEntropy_eq_symEntropy_omegaSpace {f : ℝ → ℝ} {c : ℝ}
    (hf : IsDecreasingLorenzMap f c) :
    dlmEntropy f c = symEntropy (omegaSpace (kneadingNeg f c) (kneadingPos f c)) := by
  rw [dlmEntropy_eq_symEntropy, hf.kneadingSpace_eq_omegaSpace]

/-- Empty-hole survivor entropy of a decreasing Lorenz map equals
`symEntropy (omegaSpace (kneadingNeg f c) (kneadingPos f c))`. -/
theorem IsDecreasingLorenzMap.survivorEntropy_empty_hole_eq_symEntropy_omegaSpace
    {f : ℝ → ℝ} {c : ℝ} (hf : IsDecreasingLorenzMap f c) :
    survivorEntropy f c c c = symEntropy (omegaSpace (kneadingNeg f c) (kneadingPos f c)) := by
  rw [survivorEntropy_empty_hole, hf.dlmEntropy_eq_symEntropy_omegaSpace]

/-- Full topological entropy of the negative doubling map equals $\log 2$. -/
theorem dlmEntropy_negDoublingMap :
    dlmEntropy negDoublingMap (1 / 2) = Real.log 2 := by
  rw [dlmEntropy_eq_symEntropy, kneadingSpace_negDoublingMap, symEntropy_univ]

/-- Empty-hole survivor entropy of the negative doubling map at $(1 / 2, 1 / 2)$ equals $\log 2$. -/
theorem survivorEntropy_negDoublingMap_half_half :
    survivorEntropy negDoublingMap (1 / 2) (1 / 2) (1 / 2) = Real.log 2 := by
  rw [survivorEntropy_empty_hole, dlmEntropy_negDoublingMap]

/-! ### 2. Completed survivor itinerary coding and topological conjugacy -/

/-- Symbolic itinerary of an orbit under `completedMap f c a b`: in the left-completion regime
$a = c < b$ the retained critical endpoint $c$ is coded by `.one`, and in all other regimes $c$
is coded by `.two`. -/
noncomputable def completedItinerary (f : ℝ → ℝ) (c a b x : ℝ) : ℕ → Sym :=
  fun n ↦
    let y := (completedMap f c a b)^[n] x
    if a = c ∧ c < b then (if y ≤ c then .one else .two) else (if y < c then .one else .two)

theorem completedItinerary_def (f : ℝ → ℝ) (c a b x : ℝ) (n : ℕ) :
    completedItinerary f c a b x n =
      let y := (completedMap f c a b)^[n] x
      if a = c ∧ c < b then (if y ≤ c then .one else .two)
      else (if y < c then .one else .two) := rfl

@[simp, grind =] theorem completedItinerary_apply (f : ℝ → ℝ) (c a b x : ℝ) (n : ℕ) :
    completedItinerary f c a b x n =
      if a = c ∧ c < b then (if (completedMap f c a b)^[n] x ≤ c then .one else .two)
      else (if (completedMap f c a b)^[n] x < c then .one else .two) := rfl

/-- Shift equivariance of `completedItinerary`:
$\sigma(\tau_{\widetilde{f}}(x)) = \tau_{\widetilde{f}}(\widetilde{f}(x))$. -/
theorem shift_one_completedItinerary (f : ℝ → ℝ) (c a b x : ℝ) :
    shift 1 (completedItinerary f c a b x) =
      completedItinerary f c a b (completedMap f c a b x) := by
  ext n
  rw [shift_apply, completedItinerary_apply, completedItinerary_apply, add_comm 1 n,
    Function.iterate_add_apply, Function.iterate_one]

/-- Iterated shift equivariance of `completedItinerary`. -/
@[simp] theorem shift_completedItinerary (f : ℝ → ℝ) (c a b x : ℝ) (m : ℕ) :
    shift m (completedItinerary f c a b x) =
      completedItinerary f c a b ((completedMap f c a b)^[m] x) := by
  ext n
  rw [shift_apply, completedItinerary_apply, completedItinerary_apply, add_comm m n,
    Function.iterate_add_apply]

/-- `completedItinerary f c a b` semiconjugates `completedMap f c a b` to `shift 1`. -/
theorem semiconj_completedItinerary (f : ℝ → ℝ) (c a b : ℝ) :
    Function.Semiconj (completedItinerary f c a b) (completedMap f c a b) (shift 1) :=
  fun x ↦ (shift_one_completedItinerary f c a b x).symm

/-- Subshift of completed survivor itineraries
$X_f(a, b) = \tau_{\widetilde{f}}(S_f(a, b)) \subseteq \{1, 2\}^{\mathbb{N}}$. -/
noncomputable def completedSubshift (f : ℝ → ℝ) (c a b : ℝ) : Set (ℕ → Sym) :=
  completedItinerary f c a b '' survivorSet f c a b

theorem completedSubshift_def (f : ℝ → ℝ) (c a b : ℝ) :
    completedSubshift f c a b = completedItinerary f c a b '' survivorSet f c a b := rfl

@[simp, grind =] theorem mem_completedSubshift_iff {f : ℝ → ℝ} {c a b : ℝ} {ω : ℕ → Sym} :
    ω ∈ completedSubshift f c a b ↔
      ∃ x ∈ survivorSet f c a b, completedItinerary f c a b x = ω := Iff.rfl

private theorem completedItinerary_zero_on_left {f : ℝ → ℝ} {c a b x : ℝ}
    (hac : a ≤ c) (hab : a < b) (hx : x ≤ a) :
    completedItinerary f c a b x 0 = .one := by
  rw [completedItinerary_apply, Function.iterate_zero_apply]
  by_cases hleft : a = c ∧ c < b
  · rw [ite_eq_left hleft, ite_eq_left (hx.trans (le_of_eq hleft.1))]
  · have hac_lt : a < c := lt_of_le_of_ne hac fun heq ↦ hleft ⟨heq, heq ▸ hab⟩
    rw [ite_eq_right hleft, ite_eq_left (hx.trans_lt hac_lt)]

private theorem completedItinerary_zero_on_right {f : ℝ → ℝ} {c a b x : ℝ}
    (hcb : c ≤ b) (hx : b ≤ x) :
    completedItinerary f c a b x 0 = .two := by
  rw [completedItinerary_apply, Function.iterate_zero_apply]
  by_cases hleft : a = c ∧ c < b
  · rw [ite_eq_left hleft, ite_eq_right (not_le_of_gt (hleft.2.trans_le hx))]
  · rw [ite_eq_right hleft, ite_eq_right (not_lt_of_ge (hcb.trans hx))]

private theorem survivorSet_subset_union_of_lt {f : ℝ → ℝ} {c a b : ℝ} (hab : a < b) :
    survivorSet f c a b ⊆ Icc 0 1 \ Ioo a b ∧ survivorSet f c a b ⊆ Icc 0 a ∪ Icc b 1 := by
  have h1 : survivorSet f c a b ⊆ Icc 0 1 \ Ioo a b := by
    rw [survivorSet_def, ite_eq_left hab]; exact fun _ ⟨hx, hnot⟩ ↦ ⟨hx, hnot 0⟩
  refine ⟨h1, h1.trans fun _ ⟨⟨hx0, hx1⟩, hx_not⟩ ↦ ?_⟩
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx_not
  exact hx_not.elim (fun hxa ↦ Or.inl ⟨hx0, hxa⟩) (fun hbx ↦ Or.inr ⟨hbx, hx1⟩)

private theorem iterate_completedMap_eq_of_forall_ne {f : ℝ → ℝ} {c : ℝ} (a b x : ℝ)
    {k : ℕ} (hne : ∀ j < k, f^[j] x ≠ c) :
    (completedMap f c a b)^[k] x = f^[k] x := by
  have haux : ∀ j ≤ k, (completedMap f c a b)^[j] x = f^[j] x := fun j hj ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hjk : j < k := Nat.lt_of_succ_le hj
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hjk.le,
        completedMap_of_ne f (hne j hjk)]
  exact haux k le_rfl

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Off $C(f)$, every iterate of `completedMap f c a b` agrees with $f^n$ and avoids $c$. -/
theorem iterate_completedMap_eq_of_notMem_precriticalSet (hf : IsDecreasingLorenzMap f c)
    (a b : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1 \ precriticalSet f c) (n : ℕ) :
    (completedMap f c a b)^[n] x = f^[n] x ∧ f^[n] x ∈ Icc 0 1 \ precriticalSet f c ∧
      f^[n] x ≠ c := by
  induction n with
  | zero =>
    refine ⟨rfl, hx, fun h ↦ hx.2 ?_⟩
    rw [mem_precriticalSet_iff]; exact ⟨0, by rw [hf.precriticalLevel_zero]; exact h⟩
  | succ n ih =>
    obtain ⟨heq, hfn_mem, hfn_ne⟩ := ih
    have hnext_mem : f^[n + 1] x ∈ Icc 0 1 \ precriticalSet f c := by
      rw [Function.iterate_succ_apply']
      exact ⟨hf.mapsTo hfn_mem.1,
        (hf.mem_precriticalSet_iff_of_ne hfn_mem.1 hfn_ne).not.mp hfn_mem.2⟩
    have hnext_ne : f^[n + 1] x ≠ c := fun h ↦ hnext_mem.2 <| by
      rw [mem_precriticalSet_iff]; exact ⟨0, by rw [hf.precriticalLevel_zero]; exact h⟩
    refine ⟨?_, hnext_mem, hnext_ne⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq,
      completedMap_of_ne f hfn_ne]

/-- Off $C(f)$, `completedItinerary f c a b x` coincides with `itinerary f c x`. -/
theorem completedItinerary_eq_itinerary_of_notMem_precriticalSet (hf : IsDecreasingLorenzMap f c)
    (a b : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1 \ precriticalSet f c) :
    completedItinerary f c a b x = itinerary f c x := by
  ext n
  obtain ⟨heq, _, hne⟩ := hf.iterate_completedMap_eq_of_notMem_precriticalSet a b hx n
  have hiff : f^[n] x ≤ c ↔ f^[n] x < c := ⟨fun h ↦ lt_of_le_of_ne h hne, le_of_lt⟩
  rw [completedItinerary_apply, itinerary_apply, heq]
  split_ifs <;> simp_all

/-- `leftCompletedMap f c` is strictly decreasing on $[0, c]$. -/
theorem strictAntiOn_leftCompletedMap (hf : IsDecreasingLorenzMap f c) :
    StrictAntiOn (leftCompletedMap f c) (Icc 0 c) := by
  intro x hx y hy hxy
  rcases hy.2.eq_or_lt with rfl | hyc
  · rw [leftCompletedMap_self, leftCompletedMap_of_ne f hxy.ne]
    exact hf.limLeft_lt_apply ⟨hx.1, hxy⟩
  · have hxc : x < c := hxy.trans hyc
    rw [leftCompletedMap_of_ne f hxc.ne, leftCompletedMap_of_ne f hyc.ne]
    exact hf.strictAntiOn_left ⟨hx.1, hxc⟩ ⟨hy.1, hyc⟩ hxy

/-- `rightCompletedMap f c` is strictly decreasing on $[c, 1]$. -/
theorem strictAntiOn_rightCompletedMap (hf : IsDecreasingLorenzMap f c) :
    StrictAntiOn (rightCompletedMap f c) (Icc c 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with hcx | hcx
  · subst hcx
    rw [rightCompletedMap_self, rightCompletedMap_of_ne f hxy.ne']
    exact hf.apply_lt_limRight ⟨hxy, hy.2⟩
  · have hcy : c < y := hcx.trans hxy
    rw [rightCompletedMap_of_ne f hcx.ne', rightCompletedMap_of_ne f hcy.ne']
    exact hf.strictAntiOn_right ⟨hcx, hx.2⟩ ⟨hcy, hy.2⟩ hxy

/-- For $a \le c \le b$ with $a < b$, `completedMap f c a b` is continuous and strictly decreasing
on $[0, a]$. -/
theorem continuousOn_and_strictAntiOn_completedMap_left (hf : IsDecreasingLorenzMap f c)
    {a b : ℝ} (hac : a ≤ c) (hab : a < b) :
    ContinuousOn (completedMap f c a b) (Icc 0 a) ∧
      StrictAntiOn (completedMap f c a b) (Icc 0 a) := by
  by_cases heq : a = c
  · subst heq
    rw [completedMap_def, ite_eq_left ⟨rfl, hab⟩]
    exact ⟨hf.continuousOn_leftCompletedMap, hf.strictAntiOn_leftCompletedMap⟩
  · have hac_lt : a < c := lt_of_le_of_ne hac heq
    have hsub : Icc 0 a ⊆ Ico 0 c := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hac_lt⟩
    have heq_on : EqOn (completedMap f c a b) f (Icc 0 a) :=
      fun x hx ↦ completedMap_of_ne f (hx.2.trans_lt hac_lt).ne
    exact ⟨(hf.continuousOn_left.mono hsub).congr heq_on,
      (hf.strictAntiOn_left.mono hsub).congr heq_on.symm⟩

/-- For $a \le c \le b$ with $a < b$, `completedMap f c a b` is continuous and strictly decreasing
on $[b, 1]$. -/
theorem continuousOn_and_strictAntiOn_completedMap_right (hf : IsDecreasingLorenzMap f c)
    {a b : ℝ} (hcb : c ≤ b) (hab : a < b) :
    ContinuousOn (completedMap f c a b) (Icc b 1) ∧
      StrictAntiOn (completedMap f c a b) (Icc b 1) := by
  by_cases heq : c = b
  · subst heq
    rw [completedMap_def, ite_eq_right (fun h ↦ h.2.ne rfl), ite_eq_left ⟨hab, rfl⟩]
    exact ⟨hf.continuousOn_rightCompletedMap, hf.strictAntiOn_rightCompletedMap⟩
  · have hcb_lt : c < b := lt_of_le_of_ne hcb heq
    have hsub : Icc b 1 ⊆ Ioc c 1 := fun x hx ↦ ⟨hcb_lt.trans_le hx.1, hx.2⟩
    have heq_on : EqOn (completedMap f c a b) f (Icc b 1) :=
      fun x hx ↦ completedMap_of_ne f (hcb_lt.trans_le hx.1).ne'
    exact ⟨(hf.continuousOn_right.mono hsub).congr heq_on,
      (hf.strictAntiOn_right.mono hsub).congr heq_on.symm⟩

/-- For $a \le c \le b$ with $a < b$, `completedItinerary f c a b` is continuous on
`survivorSet f c a b`. -/
theorem continuousOn_completedItinerary (hf : IsDecreasingLorenzMap f c)
    {a b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hab : a < b) :
    ContinuousOn (completedItinerary f c a b) (survivorSet f c a b) := by
  obtain ⟨hS_sub_S₀, _⟩ := survivorSet_subset_union_of_lt (f := f) (c := c) hab
  have hS₀_sub : Icc 0 1 \ Ioo a b ⊆ Icc 0 a ∪ Icc b 1 := fun _ ⟨⟨hx0, hx1⟩, hx_not⟩ ↦ by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx_not
    exact hx_not.elim (fun hxa ↦ Or.inl ⟨hx0, hxa⟩) (fun hbx ↦ Or.inr ⟨hbx, hx1⟩)
  have hsym0_cont : ContinuousOn (fun y ↦ completedItinerary f c a b y 0) (Icc 0 1 \ Ioo a b) := by
    have hL : ContinuousOn (fun y ↦ completedItinerary f c a b y 0) (Icc 0 a) :=
      continuousOn_const.congr fun _ hy ↦ completedItinerary_zero_on_left hac hab hy.2
    have hR : ContinuousOn (fun y ↦ completedItinerary f c a b y 0) (Icc b 1) :=
      continuousOn_const.congr fun _ hy ↦ completedItinerary_zero_on_right hcb hy.1
    exact (hL.union_of_isClosed hR isClosed_Icc isClosed_Icc).mono hS₀_sub
  have hT_cont : ContinuousOn (completedMap f c a b) (survivorSet f c a b) :=
    (hf.continuousOn_completedMap hac hcb hab).mono hS_sub_S₀
  have hiter_cont : ∀ n : ℕ, ContinuousOn ((completedMap f c a b)^[n]) (survivorSet f c a b) ∧
      MapsTo ((completedMap f c a b)^[n]) (survivorSet f c a b) (survivorSet f c a b) := fun n ↦ by
    induction n with
    | zero => exact ⟨continuousOn_id, fun _ hx ↦ hx⟩
    | succ n ih =>
      rw [Function.iterate_succ']
      exact ⟨hT_cont.comp ih.1 ih.2, (hf.mapsTo_survivorSet a b).comp ih.2⟩
  refine continuousOn_pi.mpr fun n ↦ ?_
  have heq : EqOn (fun x ↦ completedItinerary f c a b x n)
      ((fun y ↦ completedItinerary f c a b y 0) ∘ (completedMap f c a b)^[n])
      (survivorSet f c a b) := fun x _ ↦ by
    change completedItinerary f c a b x n =
      completedItinerary f c a b ((completedMap f c a b)^[n] x) 0
    rw [← shift_completedItinerary, shift_apply, add_zero]
  exact (hsym0_cont.comp (hiter_cont n).1 ((hiter_cont n).2.mono_right hS_sub_S₀)).congr heq

/-- `completedSubshift f c a b` is invariant under `shift 1`. -/
theorem mapsTo_shift_completedSubshift (hf : IsDecreasingLorenzMap f c) (a b : ℝ) :
    MapsTo (shift 1) (completedSubshift f c a b) (completedSubshift f c a b) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [shift_one_completedItinerary]
  exact ⟨completedMap f c a b x, hf.mapsTo_survivorSet a b hx, rfl⟩

/-- Compactness of `completedSubshift f c a b` when $a \le c \le b$ and $a < b$. -/
theorem isCompact_completedSubshift (hf : IsDecreasingLorenzMap f c)
    {a b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hab : a < b) :
    IsCompact (completedSubshift f c a b) :=
  (hf.isCompact_survivorSet hac hcb).image_of_continuousOn
    (hf.continuousOn_completedItinerary hac hcb hab)

/-- Closedness of `completedSubshift f c a b` when $a \le c \le b$ and $a < b$. -/
theorem isClosed_completedSubshift (hf : IsDecreasingLorenzMap f c)
    {a b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hab : a < b) :
    IsClosed (completedSubshift f c a b) :=
  (hf.isCompact_completedSubshift hac hcb hab).isClosed

/-- Whenever $0 \le a$ and $b \le 1$, $0$ belongs to `survivorSet f c a b`. -/
theorem zero_mem_survivorSet (hf : IsDecreasingLorenzMap f c) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) : (0 : ℝ) ∈ survivorSet f c a b := by
  rw [survivorSet_def]
  split_ifs with hab
  · refine ⟨⟨le_rfl, zero_le_one⟩, fun n ↦ ?_⟩
    obtain ⟨heq, _, _⟩ := hf.iterate_completedMap_eq_of_notMem_precriticalSet a b
      ⟨⟨le_rfl, zero_le_one⟩, hf.zero_notMem_precriticalSet⟩ n
    rw [heq]
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul, hf.iterate_two_mul_zero r]; exact fun h ↦ not_lt_of_ge ha0 h.1
    · rw [hf.iterate_two_mul_add_one_zero r]; exact fun h ↦ not_lt_of_ge hb1 h.2
  · exact ⟨le_rfl, zero_le_one⟩

end IsDecreasingLorenzMap

private theorem image_Ioo_eq_of_continuousOn_strictAntiOn {T : ℝ → ℝ} {u v : ℝ}
    (huv : u < v) (hcont : ContinuousOn T (Icc u v)) (hanti : StrictAntiOn T (Icc u v)) :
    T '' Ioo u v = Ioo (T v) (T u) := by
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨hanti ⟨hw.1.le, hw.2.le⟩ ⟨huv.le, le_rfl⟩ hw.2,
      hanti ⟨le_rfl, huv.le⟩ ⟨hw.1.le, hw.2.le⟩ hw.1⟩
  · obtain ⟨w, hwIcc, hTw⟩ := intermediate_value_Icc' huv.le hcont ⟨hy.1.le, hy.2.le⟩
    exact ⟨w, ⟨lt_of_le_of_ne hwIcc.1 fun h ↦ hy.2.ne (h ▸ hTw).symm,
      lt_of_le_of_ne hwIcc.2 fun h ↦ hy.1.ne (h ▸ hTw)⟩, hTw⟩

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Topological expansivity implies that `completedItinerary f c a b` is injective on
`survivorSet f c a b` whenever $a \le c \le b$ and $a < b$. -/
theorem injOn_completedItinerary (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hab : a < b) :
    InjOn (completedItinerary f c a b) (survivorSet f c a b) := by
  let hD := hf.isDecreasingLorenzMap
  let T := completedMap f c a b
  obtain ⟨_, hS_sub⟩ := survivorSet_subset_union_of_lt (f := f) (c := c) hab
  obtain ⟨hcontL, hantiL⟩ := hD.continuousOn_and_strictAntiOn_completedMap_left hac hab
  obtain ⟨hcontR, hantiR⟩ := hD.continuousOn_and_strictAntiOn_completedMap_right hcb hab
  suffices hlt_false : ∀ (x y : ℝ), x ∈ survivorSet f c a b → y ∈ survivorSet f c a b → x < y →
      completedItinerary f c a b x ≠ completedItinerary f c a b y by
    intro x hx y hy heq
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (hlt_false x y hx hy hxy heq).elim
    · rfl
    · exact (hlt_false y x hy hx hyx heq.symm).elim
  intro x y hx hy hxy heq
  have hstep : ∀ n : ℕ, ∃ u v : ℝ, u ∈ survivorSet f c a b ∧ v ∈ survivorSet f c a b ∧ u < v ∧
      completedItinerary f c a b u = completedItinerary f c a b v ∧
      f^[n] '' Ioo x y = Ioo u v ∧ (∀ z ∈ Ioo x y, ∀ j < n, f^[j] z ≠ c) := fun n ↦ by
    induction n with
    | zero =>
      exact ⟨x, y, hx, hy, hxy, heq, by simp, fun _ _ _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | succ n ih =>
      obtain ⟨u, v, huS, hvS, huv, huv_it, himg, hno_c⟩ := ih
      have h0_eq := congr_fun huv_it 0
      have hTu : T u ∈ survivorSet f c a b := hD.mapsTo_survivorSet a b huS
      have hTv : T v ∈ survivorSet f c a b := hD.mapsTo_survivorSet a b hvS
      have hit_next : completedItinerary f c a b (T v) = completedItinerary f c a b (T u) := by
        rw [← shift_one_completedItinerary, ← shift_one_completedItinerary, huv_it]
      rcases hS_sub huS with huL | huR
      · have hvL : v ∈ Icc 0 a := (hS_sub hvS).elim id fun hvR ↦ by
          rw [completedItinerary_zero_on_left hac hab huL.2,
            completedItinerary_zero_on_right hcb hvR.1] at h0_eq; cases h0_eq
        have hsub : Icc u v ⊆ Icc 0 a := fun _ hw ↦ ⟨huL.1.trans hw.1, hw.2.trans hvL.2⟩
        have hf_eq : EqOn f T (Ioo u v) := fun _ hw ↦
          (completedMap_of_ne f (hw.2.trans_le (hvL.2.trans hac)).ne).symm
        refine ⟨T v, T u, hTv, hTu, hantiL huL hvL huv, hit_next, ?_, fun z hz j hj ↦ ?_⟩
        · rw [Function.iterate_succ', image_comp, himg, image_congr hf_eq]
          exact image_Ioo_eq_of_continuousOn_strictAntiOn huv (hcontL.mono hsub) (hantiL.mono hsub)
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjn | rfl
          · exact hno_c z hz j hjn
          · exact ((himg ▸ mem_image_of_mem (f^[j]) hz).2.trans_le (hvL.2.trans hac)).ne
      · have hvR : v ∈ Icc b 1 := (hS_sub hvS).elim (fun hvL ↦ by
          rw [completedItinerary_zero_on_right hcb huR.1,
            completedItinerary_zero_on_left hac hab hvL.2] at h0_eq; cases h0_eq) id
        have hsub : Icc u v ⊆ Icc b 1 := fun _ hw ↦ ⟨huR.1.trans hw.1, hw.2.trans hvR.2⟩
        have hf_eq : EqOn f T (Ioo u v) := fun _ hw ↦
          (completedMap_of_ne f ((hcb.trans huR.1).trans_lt hw.1).ne').symm
        refine ⟨T v, T u, hTv, hTu, hantiR huR hvR huv, hit_next, ?_, fun z hz j hj ↦ ?_⟩
        · rw [Function.iterate_succ', image_comp, himg, image_congr hf_eq]
          exact image_Ioo_eq_of_continuousOn_strictAntiOn huv (hcontR.mono hsub) (hantiR.mono hsub)
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjn | rfl
          · exact hno_c z hz j hjn
          · exact ((hcb.trans huR.1).trans_lt (himg ▸ mem_image_of_mem (f^[j]) hz).1).ne'
  have hx0 : 0 ≤ x := (hS_sub hx).elim (fun h ↦ h.1) (fun h ↦ hD.c_pos.le.trans (hcb.trans h.1))
  have hy1 : y ≤ 1 := (hS_sub hy).elim (fun h ↦ h.2.trans (hac.trans hD.c_lt_one.le)) (fun h ↦ h.2)
  obtain ⟨z, hzIoo, hzC⟩ := hf.nonempty_Ioo_inter_precriticalSet hx0 hxy hy1
  obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hzC
  obtain ⟨_, _, _, _, _, _, _, hno_c⟩ := hstep (k + 1)
  exact hno_c z hzIoo k (Nat.lt_succ_self k) hk.2.2

/-- Bijectivity of `completedItinerary f c a b` from `survivorSet f c a b` onto
`completedSubshift f c a b` when $a \le c \le b$ and $a < b$. -/
theorem bijOn_completedItinerary (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hab : a < b) :
    BijOn (completedItinerary f c a b) (survivorSet f c a b) (completedSubshift f c a b) :=
  ⟨mapsTo_image _ _, hf.injOn_completedItinerary hac hcb hab, surjOn_image _ _⟩

/-- Homeomorphism between `survivorSet f c a b` and `completedSubshift f c a b` induced by
`completedItinerary f c a b` when $a \le c \le b$ and $a < b$. -/
noncomputable def completedItineraryHomeomorph (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hab : a < b) :
    survivorSet f c a b ≃ₜ completedSubshift f c a b := by
  let _ : CompactSpace (survivorSet f c a b) :=
    isCompact_iff_compactSpace.mp (hf.isDecreasingLorenzMap.isCompact_survivorSet hac hcb)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn (completedItinerary f c a b) (survivorSet f c a b)
      (hf.injOn_completedItinerary hac hcb hab))
    (((hf.isDecreasingLorenzMap.continuousOn_completedItinerary hac hcb hab).comp_continuous
      continuous_subtype_val Subtype.coe_prop).subtype_mk _)

@[simp, grind =] theorem completedItineraryHomeomorph_apply_coe
    (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hab : a < b) (x : survivorSet f c a b) :
    (hf.completedItineraryHomeomorph hac hcb hab x : ℕ → Sym) =
      completedItinerary f c a b x.1 := rfl

/-- Topological conjugacy: `completedItineraryHomeomorph` conjugates the restricted completed
map on `survivorSet f c a b` to the restricted unit shift on `completedSubshift f c a b`. -/
theorem semiconj_completedItineraryHomeomorph (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hab : a < b) :
    Function.Semiconj (hf.completedItineraryHomeomorph hac hcb hab)
      ((hf.isDecreasingLorenzMap.mapsTo_survivorSet a b).restrict
        (completedMap f c a b) (survivorSet f c a b) (survivorSet f c a b))
      ((hf.isDecreasingLorenzMap.mapsTo_shift_completedSubshift a b).restrict
        (shift 1) (completedSubshift f c a b) (completedSubshift f c a b)) :=
  fun x ↦ Subtype.ext (shift_one_completedItinerary f c a b x.1).symm

/-- For $a \le c \le b$ with $a < b$, `survivorEntropy f c a b` equals the symbolic entropy of
`completedSubshift f c a b`. -/
theorem survivorEntropy_eq_symEntropy_completedSubshift (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hab : a < b) :
    survivorEntropy f c a b = symEntropy (completedSubshift f c a b) := by
  rw [survivorEntropy_def, ite_eq_left hab, symEntropy_def, completedSubshift_def]
  congr 1
  exact Dynamics.coverEntropy_eq_image_of_mapsTo_of_isCompact
    (hf.isDecreasingLorenzMap.isCompact_survivorSet hac hcb)
    (hf.isDecreasingLorenzMap.mapsTo_survivorSet a b)
    (semiconj_completedItinerary f c a b)
    (hf.isDecreasingLorenzMap.continuousOn_completedItinerary hac hcb hab)
    (hf.injOn_completedItinerary hac hcb hab)

end IsExpansiveDecreasingLorenzMap

/-! ### 3. Address uniqueness off precritical orbits and negative-doubling subshifts -/

/-- If no forward shift of $v$ equals $\ell_0$ or $r_0$, then $\pi_{-2}^{-1}(\{\pi_{-2}(v)\})
= \{v\}$. -/
theorem eq_of_piNegTwo_eq_of_forall_shift_ne {v z : ℕ → Sym}
    (hno : ∀ m : ℕ, shift m v ≠ ellZero ∧ shift m v ≠ rZero)
    (hpi : piNegTwo v = piNegTwo z) : v = z := by
  by_contra hne
  obtain ⟨m, w, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := eq_prependWord_ellZero_rZero_of_piNegTwo_eq hne hpi
  · exact (hno m).1 (shift_prependWord w ellZero)
  · exact (hno m).2 (shift_prependWord w rZero)

/-- If no forward shift of $v$ equals $\ell_0$ or $r_0$, then $\pi_{-2}(v) \le \pi_{-2}(z)$ is
equivalent to `altLe v z`, and $\pi_{-2}(z) \le \pi_{-2}(v)$ is equivalent to `altLe z v`. -/
theorem piNegTwo_le_iff_altLe_of_forall_shift_ne {v z : ℕ → Sym}
    (hno : ∀ m : ℕ, shift m v ≠ ellZero ∧ shift m v ≠ rZero) :
    (piNegTwo v ≤ piNegTwo z ↔ altLe v z) ∧ (piNegTwo z ≤ piNegTwo v ↔ altLe z v) := by
  refine ⟨⟨fun hle ↦ ?_, piNegTwo_mono⟩, ⟨fun hle ↦ ?_, piNegTwo_mono⟩⟩
  · rw [← not_altLt_iff_altLe]; intro hlt
    have heq := le_antisymm hle (piNegTwo_mono (altLe_of_altLt hlt))
    exact altLt_irrefl v (eq_of_piNegTwo_eq_of_forall_shift_ne hno heq ▸ hlt)
  · rw [← not_altLt_iff_altLe]; intro hlt
    have heq := le_antisymm (piNegTwo_mono (altLe_of_altLt hlt)) hle
    exact altLt_irrefl v (eq_of_piNegTwo_eq_of_forall_shift_ne hno heq ▸ hlt)

/-- Any sequence $u$ whose forward shifts eventually hit $\ell_0$ or $r_0$ has address
$\pi_{-2}(u) \in C(T_{-2})$. -/
theorem piNegTwo_mem_precriticalSet_of_exists_shift {u : ℕ → Sym}
    (hex : ∃ m : ℕ, shift m u = ellZero ∨ shift m u = rZero) :
    piNegTwo u ∈ precriticalSet negDoublingMap (1 / 2) := by
  classical
  let k := Nat.find hex
  have hk_spec : shift k u = ellZero ∨ shift k u = rZero := Nat.find_spec hex
  have hk_min : ∀ j < k, shift j u ≠ ellZero ∧ shift j u ≠ rZero := fun j hj ↦
    ⟨fun h ↦ Nat.find_min hex hj (Or.inl h), fun h ↦ Nat.find_min hex hj (Or.inr h)⟩
  have hiter : ∀ j ≤ k, negDoublingMap^[j] (piNegTwo u) = piNegTwo (shift j u) := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hjk : j < k := Nat.lt_of_succ_le hj
      have hne_half : piNegTwo (shift j u) ≠ 1 / 2 := fun h ↦
        (piNegTwo_eq_half_iff.mp h).elim (hk_min j hjk).1 (hk_min j hjk).2
      rw [Function.iterate_succ_apply', ih hjk.le, negDoublingMap_piNegTwo_of_ne_half hne_half,
        ← shift_add]
  rw [mem_precriticalSet_iff]
  refine ⟨k, piNegTwo_mem_Icc u, fun j hj ↦ ?_, ?_⟩
  · rw [hiter j hj.le]
    exact fun h ↦ (piNegTwo_eq_half_iff.mp h).elim (hk_min j hj).1 (hk_min j hj).2
  · rw [hiter k le_rfl]
    exact hk_spec.elim (fun h ↦ by rw [h, piNegTwo_ellZero]) (fun h ↦ by rw [h, piNegTwo_rZero])

/-- If $\pi_{-2}(u) \notin C(T_{-2})$, then no forward shift of $u$ equals $\ell_0$ or $r_0$,
$\tau_{-2}(\pi_{-2}(u)) = u$, and $T_{-2}^n(\pi_{-2}(u)) = \pi_{-2}(\sigma^n(u))$ for all $n$. -/
theorem forall_shift_ne_and_iterate_piNegTwo_of_notMem_precriticalSet {u : ℕ → Sym}
    (hnot : piNegTwo u ∉ precriticalSet negDoublingMap (1 / 2)) :
    (∀ m : ℕ, shift m u ≠ ellZero ∧ shift m u ≠ rZero) ∧
      itinerary negDoublingMap (1 / 2) (piNegTwo u) = u ∧
      ∀ n : ℕ, negDoublingMap^[n] (piNegTwo u) = piNegTwo (shift n u) := by
  have hno : ∀ m : ℕ, shift m u ≠ ellZero ∧ shift m u ≠ rZero := fun m ↦
    ⟨fun h ↦ hnot (piNegTwo_mem_precriticalSet_of_exists_shift ⟨m, Or.inl h⟩),
      fun h ↦ hnot (piNegTwo_mem_precriticalSet_of_exists_shift ⟨m, Or.inr h⟩)⟩
  have hitin : itinerary negDoublingMap (1 / 2) (piNegTwo u) = u :=
    itinerary_negDoublingMap_piNegTwo hno
  refine ⟨hno, hitin, fun n ↦ ?_⟩
  obtain ⟨_, hfn_mem, _⟩ :=
    isDecreasingLorenzMap_negDoublingMap.iterate_completedMap_eq_of_notMem_precriticalSet
      (1 / 2) (1 / 2) ⟨piNegTwo_mem_Icc u, hnot⟩ n
  rw [← piNegTwo_itinerary_negDoublingMap hfn_mem.1 hfn_mem.2, ← shift_itinerary, hitin]

/-- For any boundary pair $(b_a, b_b) \in 1\{1, 2\}^{\mathbb{N}} \times 2\{1, 2\}^{\mathbb{N}}$
whose addresses $p_1 = \pi_{-2}(b_a)$ and $q_1 = \pi_{-2}(b_b)$ satisfy $p_1 < q_1$:
1. `completedSubshift negDoublingMap (1 / 2) p₁ q₁ ∆ omegaSpace ba bb` is countable;
2. `survivorEntropy negDoublingMap (1 / 2) p₁ q₁ = symEntropy (omegaSpace ba bb)`;
3. if $p_1 < 1 / 2 < q_1$, `completedSubshift negDoublingMap (1 / 2) p₁ q₁ = omegaSpace ba bb`. -/
theorem negDoubling_completedSubshift_and_entropy_of_lt {ba bb : ℕ → Sym}
    (hba0 : ba 0 = .one) (hbb0 : bb 0 = .two) (hpq : piNegTwo ba < piNegTwo bb) :
    let p₁ := piNegTwo ba
    let q₁ := piNegTwo bb
    (symmDiff (completedSubshift negDoublingMap (1 / 2) p₁ q₁) (omegaSpace ba bb)).Countable ∧
      survivorEntropy negDoublingMap (1 / 2) p₁ q₁ = symEntropy (omegaSpace ba bb) ∧
      (p₁ < 1 / 2 ∧ 1 / 2 < q₁ →
        completedSubshift negDoublingMap (1 / 2) p₁ q₁ = omegaSpace ba bb) := by
  intro p₁ q₁
  have hp_half : p₁ ≤ 1 / 2 := piNegTwo_le_half_of_head_one hba0
  have hq_half : 1 / 2 ≤ q₁ := half_le_piNegTwo_of_head_two hbb0
  let C₂ := precriticalSet negDoublingMap (1 / 2)
  let Esym : Set (ℕ → Sym) := {ω | ∃ m : ℕ, shift m ω = ellZero} ∪
    {ω | ∃ m : ℕ, shift m ω = rZero}
  have hdiff_left : completedSubshift negDoublingMap (1 / 2) p₁ q₁ \ omegaSpace ba bb ⊆
      completedItinerary negDoublingMap (1 / 2) p₁ q₁ ''
        (survivorSet negDoublingMap (1 / 2) p₁ q₁ ∩ C₂) := by
    rintro ω ⟨⟨x, hxS, rfl⟩, hnot_om⟩
    by_cases hxC : x ∈ C₂
    · exact ⟨x, ⟨hxS, hxC⟩, rfl⟩
    · exfalso
      have hxIcc : x ∈ Icc 0 1 := ((survivorSet_subset_union_of_lt hpq).1 hxS).1
      have hxc : x ∈ Icc 0 1 \ C₂ := ⟨hxIcc, hxC⟩
      let hD₂ := isDecreasingLorenzMap_negDoublingMap
      rw [hD₂.completedItinerary_eq_itinerary_of_notMem_precriticalSet p₁ q₁ hxc] at hnot_om
      let u := itinerary negDoublingMap (1 / 2) x
      have hpi_u : piNegTwo u = x := piNegTwo_itinerary_negDoublingMap hxIcc hxC
      obtain ⟨hno_u, _, hiter_u⟩ :=
        forall_shift_ne_and_iterate_piNegTwo_of_notMem_precriticalSet (hpi_u.symm ▸ hxC)
      refine hnot_om (mem_omegaSpace_iff_altLe_or_altLe.mpr fun n ↦ ?_)
      have hno_sn : ∀ m : ℕ, shift m (shift n u) ≠ ellZero ∧ shift m (shift n u) ≠ rZero :=
        fun m ↦ by rw [← shift_add]; exact hno_u (n + m)
      obtain ⟨heq_it, _, _⟩ :=
        isDecreasingLorenzMap_negDoublingMap.iterate_completedMap_eq_of_notMem_precriticalSet
          p₁ q₁ hxc n
      have hnot_Ioo : negDoublingMap^[n] x ∉ Ioo p₁ q₁ := by
        rw [survivorSet_def, ite_eq_left hpq] at hxS; exact heq_it ▸ hxS.2 n
      rw [← hpi_u, hiter_u n, mem_Ioo, not_and_or, not_lt, not_lt] at hnot_Ioo
      exact hnot_Ioo.elim
        (fun hle ↦ Or.inl ((piNegTwo_le_iff_altLe_of_forall_shift_ne hno_sn).1.mp hle))
        (fun hge ↦ Or.inr ((piNegTwo_le_iff_altLe_of_forall_shift_ne hno_sn).2.mp hge))
  have hdiff_right :
      omegaSpace ba bb \ completedSubshift negDoublingMap (1 / 2) p₁ q₁ ⊆ Esym := by
    rintro ω ⟨hω_om, hnot_sub⟩
    by_contra hnot_E
    have hx_not_C : piNegTwo ω ∉ C₂ := fun hC ↦ by
      obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hC
      have hiter : ∀ j ≤ k, negDoublingMap^[j] (piNegTwo ω) = piNegTwo (shift j ω) := fun j hj ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          have hjk : j < k := Nat.lt_of_succ_le hj
          rw [Function.iterate_succ_apply', ih hjk.le,
            negDoublingMap_piNegTwo_of_ne_half (hk.2.1 j hjk ∘ (ih hjk.le).trans), ← shift_add]
      rcases piNegTwo_eq_half_iff.mp ((hiter k le_rfl).symm.trans hk.2.2) with h | h
      · exact hnot_E (Or.inl ⟨k, h⟩)
      · exact hnot_E (Or.inr ⟨k, h⟩)
    obtain ⟨_, hitin, hiter⟩ :=
      forall_shift_ne_and_iterate_piNegTwo_of_notMem_precriticalSet hx_not_C
    have hx_surv : piNegTwo ω ∈ survivorSet negDoublingMap (1 / 2) p₁ q₁ := by
      rw [survivorSet_def, ite_eq_left hpq]
      refine ⟨piNegTwo_mem_Icc ω, fun n ↦ ?_⟩
      obtain ⟨heq_it, _, _⟩ :=
        isDecreasingLorenzMap_negDoublingMap.iterate_completedMap_eq_of_notMem_precriticalSet
          p₁ q₁ ⟨piNegTwo_mem_Icc ω, hx_not_C⟩ n
      rw [heq_it, hiter n, mem_Ioo, not_and_or, not_lt, not_lt]
      exact (mem_omegaSpace_iff_altLe_or_altLe.mp hω_om n).elim
        (fun hle ↦ Or.inl (piNegTwo_mono hle)) (fun hge ↦ Or.inr (piNegTwo_mono hge))
    have hcomp_eq :=
      isDecreasingLorenzMap_negDoublingMap.completedItinerary_eq_itinerary_of_notMem_precriticalSet
        p₁ q₁ ⟨piNegTwo_mem_Icc ω, hx_not_C⟩
    exact hnot_sub ⟨piNegTwo ω, hx_surv, hcomp_eq.trans hitin⟩
  have hcnt :
      (symmDiff (completedSubshift negDoublingMap (1 / 2) p₁ q₁) (omegaSpace ba bb)).Countable := by
    rw [symmDiff_def]
    exact (((isDecreasingLorenzMap_negDoublingMap.countable_precriticalSet.mono
      inter_subset_right).image _).mono hdiff_left).union
      (((countable_preimages_shift ellZero).union
        (countable_preimages_shift rZero)).mono hdiff_right)
  have hent : survivorEntropy negDoublingMap (1 / 2) p₁ q₁ = symEntropy (omegaSpace ba bb) := by
    have h1 :=
      isExpansiveDecreasingLorenzMap_negDoublingMap.survivorEntropy_eq_symEntropy_completedSubshift
        hp_half hq_half hpq
    rw [h1]
    exact symEntropy_eq_of_countable_symmDiff
      (isDecreasingLorenzMap_negDoublingMap.isClosed_completedSubshift hp_half hq_half hpq)
      (isDecreasingLorenzMap_negDoublingMap.mapsTo_shift_completedSubshift p₁ q₁)
      (isClosed_omegaSpace ba bb) (mapsTo_shift_omegaSpace ba bb 1) hcnt
  refine ⟨hcnt, hent, fun ⟨hp_lt, hq_gt⟩ ↦ ?_⟩
  have hba_lt_ell : altLt ba ellZero := altLt_iff_altLe_and_ne.mpr
    ⟨altLe_ellZero_of_head_one hba0, fun h ↦ hp_lt.ne (by dsimp [p₁]; rw [h, piNegTwo_ellZero])⟩
  have hr_lt_bb : altLt rZero bb := altLt_iff_altLe_and_ne.mpr
    ⟨altLe_rZero_of_head_two hbb0, fun h ↦ hq_gt.ne (by dsimp [q₁]; rw [← h, piNegTwo_rZero])⟩
  refine Subset.antisymm (fun ω hω ↦ ?_) (fun ω hω ↦ ?_)
  · by_contra hnot
    obtain ⟨x, ⟨hxS, hxC⟩, _⟩ := hdiff_left ⟨hω, hnot⟩
    obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hxC
    have hiter_eq := iterate_completedMap_eq_of_forall_ne p₁ q₁ x hk.2.1
    rw [survivorSet_def, ite_eq_left hpq] at hxS
    exact hxS.2 k (hiter_eq ▸ hk.2.2 ▸ ⟨hp_lt, hq_gt⟩)
  · by_contra hnot
    rcases hdiff_right ⟨hω, hnot⟩ with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact hω m (hm ▸ ⟨hba_lt_ell, altLt_trans altLt_ellZero_rZero hr_lt_bb⟩)
    · exact hω m (hm ▸ ⟨altLt_trans hba_lt_ell altLt_ellZero_rZero, hr_lt_bb⟩)

/-! ### 4. Two-hole symbolic reduction for expansive decreasing Lorenz maps -/

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Symbolic and negative-base address bounds for a hole $(a, b)$ of an expansive decreasing
Lorenz map with $a \in (0, c]$ and $b \in [c, 1)$. -/
theorem twoHoles_bounds (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (ha : a ∈ Ioc 0 c) (hb : b ∈ Ico c 1) :
    let ba := lowerItinerary f c a
    let bb := upperItinerary f c b
    let kNeg := kneadingNeg f c
    let kPos := kneadingPos f c
    let p₀ := piNegTwo kNeg
    let q₀ := piNegTwo kPos
    let p₁ := piNegTwo ba
    let q₁ := piNegTwo bb
    ba 0 = .one ∧ bb 0 = .two ∧
      altLt eZero ba ∧ altLe ba kNeg ∧ altLe kPos bb ∧ altLt bb eOne ∧
      p₁ ≤ p₀ ∧ q₀ ≤ q₁ ∧ Ioo p₀ q₀ ⊆ Ioo p₁ q₁ ∧
      0 < p₁ ∧ p₁ ≤ 1 / 2 ∧ 1 / 2 ≤ q₁ ∧ q₁ < 1 ∧
      (a < c → altLt ba kNeg ∧ p₁ < 1 / 2) ∧
      (c < b → altLt kPos bb ∧ 1 / 2 < q₁) ∧
      (a < b → p₁ < q₁) := by
  intro ba bb kNeg kPos p₀ q₀ p₁ q₁
  let hD := hf.isDecreasingLorenzMap
  have haIcc : a ∈ Icc 0 1 := ⟨ha.1.le, ha.2.trans hD.c_lt_one.le⟩
  have hbIcc : b ∈ Icc 0 1 := ⟨hD.c_pos.le.trans hb.1, hb.2.le⟩
  have hba0 : ba 0 = .one := hD.lowerItinerary_zero_eq_one ha
  have hbb0 : bb 0 = .two := hD.upperItinerary_zero_eq_two hb
  have he0_lt_ba : altLt eZero ba := by
    rw [← hD.upperItinerary_zero]; exact hf.altLt_upper_lower_of_lt ⟨le_rfl, zero_le_one⟩ haIcc ha.1
  have hbb_lt_e1 : altLt bb eOne := by
    rw [← hD.lowerItinerary_one]; exact hf.altLt_upper_lower_of_lt hbIcc ⟨zero_le_one, le_rfl⟩ hb.2
  have hac_lt_imp : a < c → altLt ba kNeg ∧ p₁ < 1 / 2 := fun hac_lt ↦ by
    have hlt_k : altLt ba kNeg := altLt_of_altLe_of_altLt (hD.altLe_lower_upper haIcc)
      (hf.altLt_upper_lower_of_lt haIcc hD.c_mem_Icc hac_lt)
    have hlt_ell := altLt_of_altLt_of_altLe hlt_k (altLe_ellZero_of_head_one hD.kneadingNeg_zero)
    refine ⟨hlt_k, lt_of_le_of_ne (piNegTwo_le_half_of_head_one hba0) fun hhalf ↦ ?_⟩
    rcases piNegTwo_eq_half_iff.mp hhalf with h | h
    · exact altLt_irrefl ellZero (h ▸ hlt_ell)
    · rw [h, rZero_zero] at hba0; cases hba0
  have hcb_lt_imp : c < b → altLt kPos bb ∧ 1 / 2 < q₁ := fun hcb_lt ↦ by
    have hlt_k : altLt kPos bb := altLt_of_altLt_of_altLe
      (hf.altLt_upper_lower_of_lt hD.c_mem_Icc hbIcc hcb_lt) (hD.altLe_lower_upper hbIcc)
    have hlt_r := altLt_of_altLe_of_altLt (altLe_rZero_of_head_two hD.kneadingPos_zero) hlt_k
    refine ⟨hlt_k, lt_of_le_of_ne (half_le_piNegTwo_of_head_two hbb0) fun hhalf ↦ ?_⟩
    rcases piNegTwo_eq_half_iff.mp hhalf.symm with h | h
    · rw [h, ellZero_zero] at hbb0; cases hbb0
    · exact altLt_irrefl rZero (h ▸ hlt_r)
  have hba_le_kNeg : altLe ba kNeg :=
    ha.2.eq_or_lt.elim (fun heq ↦ Or.inl (by dsimp [ba, kNeg, kneadingNeg_def]; rw [heq]))
      fun hlt ↦ altLe_of_altLt (hac_lt_imp hlt).1
  have hkPos_le_bb : altLe kPos bb :=
    hb.1.eq_or_lt.elim (fun heq ↦ Or.inl (by dsimp [bb, kPos, kneadingPos_def]; rw [heq]))
      fun hlt ↦ altLe_of_altLt (hcb_lt_imp hlt).1
  have hp1_le_p0 : p₁ ≤ p₀ := piNegTwo_mono hba_le_kNeg
  have hq0_le_q1 : q₀ ≤ q₁ := piNegTwo_mono hkPos_le_bb
  have hp1_pos : 0 < p₁ := lt_of_le_of_ne (piNegTwo_nonneg ba) fun h0 ↦
    altLt_irrefl eZero (piNegTwo_eq_zero_iff.mp h0.symm ▸ he0_lt_ba)
  have hp1_half : p₁ ≤ 1 / 2 := piNegTwo_le_half_of_head_one hba0
  have hq1_half : 1 / 2 ≤ q₁ := half_le_piNegTwo_of_head_two hbb0
  have hq1_lt : q₁ < 1 := lt_of_le_of_ne (piNegTwo_le_one bb) fun h1 ↦
    altLt_irrefl eOne (piNegTwo_eq_one_iff.mp h1 ▸ hbb_lt_e1)
  refine ⟨hba0, hbb0, he0_lt_ba, hba_le_kNeg, hkPos_le_bb, hbb_lt_e1, hp1_le_p0, hq0_le_q1,
    Ioo_subset_Ioo hp1_le_p0 hq0_le_q1, hp1_pos, hp1_half, hq1_half, hq1_lt,
    hac_lt_imp, hcb_lt_imp, fun hab ↦ ?_⟩
  rcases ha.2.eq_or_lt with rfl | hac_lt
  · exact hp1_half.trans_lt (hcb_lt_imp hab).2
  · exact (hac_lt_imp hac_lt).2.trans_le hq1_half

private theorem mem_survivorSet_iff_itinerary_mem_omegaSpace
    (hf : IsExpansiveDecreasingLorenzMap f c) {a b x : ℝ}
    (ha : a ∈ Ioc 0 c) (hb : b ∈ Ico c 1) (hab : a < b)
    (hx : x ∈ Icc 0 1 \ precriticalSet f c) :
    x ∈ survivorSet f c a b ↔
      itinerary f c x ∈ omegaSpace (lowerItinerary f c a) (upperItinerary f c b) := by
  let hD := hf.isDecreasingLorenzMap
  have haIcc : a ∈ Icc 0 1 := ⟨ha.1.le, ha.2.trans hD.c_lt_one.le⟩
  have hbIcc : b ∈ Icc 0 1 := ⟨hD.c_pos.le.trans hb.1, hb.2.le⟩
  have hnot_iff : ∀ {y : ℝ}, (hy : y ∈ Icc 0 1 \ precriticalSet f c) →
      (y ∉ Ioo a b ↔
        ¬ inAltIoo (lowerItinerary f c a) (upperItinerary f c b) (itinerary f c y)) := by
    intro y hy
    have hlow_y := hD.lowerItinerary_eq_itinerary hy
    have hupp_y := hD.upperItinerary_eq_itinerary hy
    have hle_a : y ≤ a ↔ altLe (itinerary f c y) (lowerItinerary f c a) :=
      ⟨fun hya ↦ hya.eq_or_lt.elim (fun h ↦ by subst h; rw [← hlow_y]; exact altLe_refl _)
        (fun hlt ↦ by
          rw [← hupp_y]; exact altLe_of_altLt (hf.altLt_upper_lower_of_lt hy.1 haIcc hlt)),
       fun hle ↦ by_contra fun hgt ↦ not_altLt_iff_altLe.mpr hle <| by
        rw [← hlow_y]; exact altLt_of_altLe_of_altLt (hD.altLe_lower_upper haIcc)
          (hf.altLt_upper_lower_of_lt haIcc hy.1 (not_le.mp hgt))⟩
    have hge_b : b ≤ y ↔ altLe (upperItinerary f c b) (itinerary f c y) :=
      ⟨fun hby ↦ hby.eq_or_lt.elim (fun h ↦ by subst h; rw [← hupp_y]; exact altLe_refl _)
        (fun hlt ↦ by
          rw [← hlow_y]; exact altLe_of_altLt (hf.altLt_upper_lower_of_lt hbIcc hy.1 hlt)),
       fun hge ↦ by_contra fun hlt_b ↦ not_altLt_iff_altLe.mpr hge <| by
        rw [← hupp_y]; exact altLt_of_altLt_of_altLe
          (hf.altLt_upper_lower_of_lt hy.1 hbIcc (not_le.mp hlt_b)) (hD.altLe_lower_upper hbIcc)⟩
    rw [mem_Ioo, not_and_or, not_lt, not_lt, inAltIoo_iff, not_and_or, not_altLt_iff_altLe,
      not_altLt_iff_altLe, hle_a, hge_b]
  rw [survivorSet_def, ite_eq_left hab, mem_ofPred_eq, and_iff_right hx.1, mem_omegaSpace_iff]
  refine forall_congr' fun n ↦ ?_
  obtain ⟨heq_it, hfn_mem, _⟩ := hD.iterate_completedMap_eq_of_notMem_precriticalSet a b hx n
  rw [heq_it, shift_itinerary, ← inAltIoo_iff]
  exact hnot_iff hfn_mem

/-- For $a \in (0, c]$, $b \in [c, 1)$, and $a < b$, `completedSubshift f c a b` has countable
symmetric difference with $\Omega(\tau_f(a-), \tau_f(b+))$. -/
theorem countable_symmDiff_completedSubshift_omegaSpace
    (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (ha : a ∈ Ioc 0 c) (hb : b ∈ Ico c 1) (hab : a < b) :
    (symmDiff (completedSubshift f c a b)
      (omegaSpace (lowerItinerary f c a) (upperItinerary f c b))).Countable := by
  let hD := hf.isDecreasingLorenzMap
  let ba := lowerItinerary f c a
  let bb := upperItinerary f c b
  obtain ⟨_, _, _, hba_le, hkPos_le, _, _, _, _, _, _, _, _, _, _, _⟩ := hf.twoHoles_bounds ha hb
  have hom_sub : omegaSpace ba bb ⊆ kneadingSpace f c := by
    rw [hD.kneadingSpace_eq_omegaSpace]; exact omegaSpace_anti_left_mono_right hba_le hkPos_le
  have hdiff_left : completedSubshift f c a b \ omegaSpace ba bb ⊆
      completedItinerary f c a b '' precriticalSet f c := by
    rintro ω ⟨⟨x, hxS, rfl⟩, hnot_om⟩
    by_cases hxC : x ∈ precriticalSet f c
    · exact ⟨x, hxC, rfl⟩
    · exfalso
      have hxc : x ∈ Icc 0 1 \ precriticalSet f c :=
        ⟨((survivorSet_subset_union_of_lt hab).1 hxS).1, hxC⟩
      rw [hD.completedItinerary_eq_itinerary_of_notMem_precriticalSet a b hxc] at hnot_om
      exact hnot_om ((hf.mem_survivorSet_iff_itinerary_mem_omegaSpace ha hb hab hxc).mp hxS)
  have hdiff_right : omegaSpace ba bb \ completedSubshift f c a b ⊆
      lowerItinerary f c '' precriticalSet f c ∪ upperItinerary f c '' precriticalSet f c := by
    rintro ω ⟨hω_om, hnot_sub⟩
    obtain ⟨x, hxIcc, hω_eq⟩ := hom_sub hω_om
    by_cases hxC : x ∈ precriticalSet f c
    · exact hω_eq.elim (fun h ↦ Or.inl ⟨x, hxC, h.symm⟩) (fun h ↦ Or.inr ⟨x, hxC, h.symm⟩)
    · exfalso
      have hxc : x ∈ Icc 0 1 \ precriticalSet f c := ⟨hxIcc, hxC⟩
      have hω_it : ω = itinerary f c x :=
        hω_eq.elim (fun h ↦ h.trans (hD.lowerItinerary_eq_itinerary hxc))
          (fun h ↦ h.trans (hD.upperItinerary_eq_itinerary hxc))
      have hxS :=
        (hf.mem_survivorSet_iff_itinerary_mem_omegaSpace ha hb hab hxc).mpr (hω_it ▸ hω_om)
      exact hnot_sub ⟨x, hxS,
        (hD.completedItinerary_eq_itinerary_of_notMem_precriticalSet a b hxc).trans hω_it.symm⟩
  rw [symmDiff_def]
  exact ((hD.countable_precriticalSet.image _).mono hdiff_left).union
    (((hD.countable_precriticalSet.image _).union
      (hD.countable_precriticalSet.image _)).mono hdiff_right)

/-- For a hole strictly containing the critical point ($0 < a < c < b < 1$), the completed
subshift `completedSubshift f c a b` equals $\Omega(\tau_f(a-), \tau_f(b+))$ on the nose. -/
theorem completedSubshift_eq_omegaSpace (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (ha0 : 0 < a) (hac : a < c) (hcb : c < b) (hb1 : b < 1) :
    completedSubshift f c a b = omegaSpace (lowerItinerary f c a) (upperItinerary f c b) := by
  let hD := hf.isDecreasingLorenzMap
  have ha : a ∈ Ioc 0 c := ⟨ha0, hac.le⟩
  have hb : b ∈ Ico c 1 := ⟨hcb.le, hb1⟩
  have hab : a < b := hac.trans hcb
  let ba := lowerItinerary f c a
  let bb := upperItinerary f c b
  obtain ⟨_, _, _, hba_le, hkPos_le, _, _, _, _, _, _, _, _, hac_imp, hcb_imp, _⟩ :=
    hf.twoHoles_bounds ha hb
  have hkNeg_lt_kPos := altLt_of_head_one_two hD.kneadingNeg_zero hD.kneadingPos_zero
  have hkNeg_in : inAltIoo ba bb (kneadingNeg f c) :=
    ⟨(hac_imp hac).1, altLt_trans hkNeg_lt_kPos (hcb_imp hcb).1⟩
  have hkPos_in : inAltIoo ba bb (kneadingPos f c) :=
    ⟨altLt_trans (hac_imp hac).1 hkNeg_lt_kPos, (hcb_imp hcb).1⟩
  have hom_sub : omegaSpace ba bb ⊆ kneadingSpace f c := by
    rw [hD.kneadingSpace_eq_omegaSpace]; exact omegaSpace_anti_left_mono_right hba_le hkPos_le
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hxS, rfl⟩
    have hxIcc : x ∈ Icc 0 1 := ((survivorSet_subset_union_of_lt hab).1 hxS).1
    have hx_notC : x ∉ precriticalSet f c := fun hxC ↦ by
      obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hxC
      have hiter_eq := iterate_completedMap_eq_of_forall_ne a b x hk.2.1
      rw [survivorSet_def, ite_eq_left hab] at hxS
      exact hxS.2 k (hiter_eq ▸ hk.2.2 ▸ ⟨hac, hcb⟩)
    rw [hD.completedItinerary_eq_itinerary_of_notMem_precriticalSet a b ⟨hxIcc, hx_notC⟩]
    exact (hf.mem_survivorSet_iff_itinerary_mem_omegaSpace ha hb hab ⟨hxIcc, hx_notC⟩).mp hxS
  · intro ω hω
    obtain ⟨x, hxIcc, hω_eq⟩ := hom_sub hω
    have hx_notC : x ∉ precriticalSet f c := fun hxC ↦ by
      obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hxC
      have hLU := hD.lower_upper_itinerary_of_mem_precriticalLevel k hk
      have hshift_k : shift k ω = kneadingNeg f c ∨ shift k ω = kneadingPos f c := by
        rcases Nat.even_or_odd k with he | ho
        · obtain ⟨hL, hU⟩ := hLU.1 he
          exact hω_eq.elim (fun h ↦ Or.inl (by rw [h, hL, shift_prependWord]))
            (fun h ↦ Or.inr (by rw [h, hU, shift_prependWord]))
        · obtain ⟨hL, hU⟩ := hLU.2 ho
          exact hω_eq.elim (fun h ↦ Or.inr (by rw [h, hL, shift_prependWord]))
            (fun h ↦ Or.inl (by rw [h, hU, shift_prependWord]))
      exact hshift_k.elim (fun h ↦ hω k (h ▸ hkNeg_in)) (fun h ↦ hω k (h ▸ hkPos_in))
    have hxc : x ∈ Icc 0 1 \ precriticalSet f c := ⟨hxIcc, hx_notC⟩
    have hω_it : ω = itinerary f c x :=
      hω_eq.elim (fun h ↦ h.trans (hD.lowerItinerary_eq_itinerary hxc))
        (fun h ↦ h.trans (hD.upperItinerary_eq_itinerary hxc))
    exact ⟨x, (hf.mem_survivorSet_iff_itinerary_mem_omegaSpace ha hb hab hxc).mpr (hω_it ▸ hω),
      (hD.completedItinerary_eq_itinerary_of_notMem_precriticalSet a b hxc).trans hω_it.symm⟩

/-- Unconditional entropy correspondence for all holes $a \in (0, c]$, $b \in [c, 1)$ (including
empty and critical-endpoint holes):
$h_{\mathrm{top}}(S_f(a, b)) = h_{\mathrm{top}}(\Omega(\tau_f(a-), \tau_f(b+)))
= h_{\mathrm{top}}(S_{-2}(p_1, q_1))$. -/
theorem survivorEntropy_eq_symEntropy_and_negDoubling
    (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (ha : a ∈ Ioc 0 c) (hb : b ∈ Ico c 1) :
    let ba := lowerItinerary f c a
    let bb := upperItinerary f c b
    let p₁ := piNegTwo ba
    let q₁ := piNegTwo bb
    survivorEntropy f c a b = symEntropy (omegaSpace ba bb) ∧
      symEntropy (omegaSpace ba bb) = survivorEntropy negDoublingMap (1 / 2) p₁ q₁ ∧
      survivorEntropy f c a b = survivorEntropy negDoublingMap (1 / 2) p₁ q₁ := by
  intro ba bb p₁ q₁
  let hD := hf.isDecreasingLorenzMap
  obtain ⟨hba0, hbb0, _, _, _, _, _, _, _, _, hp1_half, hq1_half, _, _, _, _⟩ :=
    hf.twoHoles_bounds ha hb
  have hent_f : survivorEntropy f c a b = symEntropy (omegaSpace ba bb) := by
    by_cases hab : a < b
    · rw [hf.survivorEntropy_eq_symEntropy_completedSubshift ha.2 hb.1 hab]
      exact symEntropy_eq_of_countable_symmDiff
        (hD.isClosed_completedSubshift ha.2 hb.1 hab) (hD.mapsTo_shift_completedSubshift a b)
        (isClosed_omegaSpace ba bb) (mapsTo_shift_omegaSpace ba bb 1)
        (hf.countable_symmDiff_completedSubshift_omegaSpace ha hb hab)
    · have hac_eq : a = c := le_antisymm ha.2 (hb.1.trans (not_lt.mp hab))
      have hbc_eq : b = c := le_antisymm ((not_lt.mp hab).trans ha.2) hb.1
      subst hac_eq; subst hbc_eq
      exact hD.survivorEntropy_empty_hole_eq_symEntropy_omegaSpace
  have hent_neg2 : symEntropy (omegaSpace ba bb) =
      survivorEntropy negDoublingMap (1 / 2) p₁ q₁ := by
    rcases lt_or_eq_of_le (hp1_half.trans hq1_half) with hpq_lt | hpq_eq
    · exact (negDoubling_completedSubshift_and_entropy_of_lt hba0 hbb0 hpq_lt).2.1.symm
    · obtain ⟨hba_ell, hbb_r⟩ := (piNegTwo_eq_iff_eq_ellZero_rZero hba0 hbb0).mp hpq_eq
      dsimp only [ba, bb, p₁, q₁]
      rw [hba_ell, hbb_r, piNegTwo_ellZero, piNegTwo_rZero, symEntropy_omegaSpace_ellZero_rZero,
        survivorEntropy_negDoublingMap_half_half]
  exact ⟨hent_f, hent_neg2, hent_f.trans hent_neg2⟩

/-- Full two-hole symbolic reduction package for an expansive decreasing Lorenz map with hole
$(a, b)$ ($0 < a \le c \le b < 1$). -/
theorem twoHoles_correspondence (hf : IsExpansiveDecreasingLorenzMap f c)
    {a b : ℝ} (ha : a ∈ Ioc 0 c) (hb : b ∈ Ico c 1) :
    let ba := lowerItinerary f c a
    let bb := upperItinerary f c b
    let p₀ := piNegTwo (kneadingNeg f c)
    let q₀ := piNegTwo (kneadingPos f c)
    let p₁ := piNegTwo ba
    let q₁ := piNegTwo bb
    Ioo p₀ q₀ ⊆ Ioo p₁ q₁ ∧
      p₁ ≤ p₀ ∧ q₀ ≤ q₁ ∧
      0 < p₁ ∧ p₁ ≤ 1 / 2 ∧ 1 / 2 ≤ q₁ ∧ q₁ < 1 ∧
      survivorEntropy f c a b = symEntropy (omegaSpace ba bb) ∧
      symEntropy (omegaSpace ba bb) = survivorEntropy negDoublingMap (1 / 2) p₁ q₁ ∧
      survivorEntropy f c a b = survivorEntropy negDoublingMap (1 / 2) p₁ q₁ ∧
      (a < b → p₁ < q₁ ∧
        (symmDiff (completedSubshift f c a b) (omegaSpace ba bb)).Countable ∧
        (symmDiff (completedSubshift negDoublingMap (1 / 2) p₁ q₁)
          (omegaSpace ba bb)).Countable) ∧
      (a < c ∧ c < b →
        completedSubshift f c a b = omegaSpace ba bb ∧
        completedSubshift negDoublingMap (1 / 2) p₁ q₁ = omegaSpace ba bb) := by
  intro ba bb p₀ q₀ p₁ q₁
  obtain ⟨hba0, hbb0, _, _, _, _, hp10, hq01, hIoo, hp1_pos, hp1_half, hq1_half, hq1_lt,
      hac_imp, hcb_imp, hab_imp⟩ := hf.twoHoles_bounds ha hb
  obtain ⟨hent1, hent2, hent3⟩ := hf.survivorEntropy_eq_symEntropy_and_negDoubling ha hb
  refine ⟨hIoo, hp10, hq01, hp1_pos, hp1_half, hq1_half, hq1_lt, hent1, hent2, hent3,
    fun hab ↦ ?_, fun ⟨hac, hcb⟩ ↦ ?_⟩
  · have hpq := hab_imp hab
    exact ⟨hpq, hf.countable_symmDiff_completedSubshift_omegaSpace ha hb hab,
      (negDoubling_completedSubshift_and_entropy_of_lt hba0 hbb0 hpq).1⟩
  · have hp_lt := (hac_imp hac).2
    have hq_gt := (hcb_imp hcb).2
    exact ⟨hf.completedSubshift_eq_omegaSpace ha.1 hac hcb hb.2,
      (negDoubling_completedSubshift_and_entropy_of_lt hba0 hbb0 (hp_lt.trans hq_gt)).2.2
        ⟨hp_lt, hq_gt⟩⟩

end IsExpansiveDecreasingLorenzMap

/-! ### 5. Decreasing Lorenz realization and parameter transfer -/

/-- Forward decreasing Lorenz map realization from a hole $(a, b)$ of an expansive decreasing
Lorenz map: if $\mathbf{a} = \tau_f(a-)$ and $\mathbf{b} = \tau_f(b+)$ are weak-admissible and
satisfy $\sigma(\mathbf{a}) \prec \sigma(\mathbf{b})$, then there exists a decreasing Lorenz map
$g$ with critical point $c_g$, kneading pair $(\mathbf{a}, \mathbf{b})$, and
$\Omega(g) = \Omega(\mathbf{a}, \mathbf{b})$. -/
theorem exists_dlm_of_edlm_hole {f : ℝ → ℝ} {c a b : ℝ}
    (hf : IsExpansiveDecreasingLorenzMap f c)
    (ha : a ∈ Ioc 0 c) (hb : b ∈ Ico c 1)
    (hAdm : IsWeakAdmissible (lowerItinerary f c a) (upperItinerary f c b))
    (hJump : altLt (shift 1 (lowerItinerary f c a)) (shift 1 (upperItinerary f c b))) :
    ∃ (g : ℝ → ℝ) (c_g : ℝ),
      IsDecreasingLorenzMap g c_g ∧
        kneadingNeg g c_g = lowerItinerary f c a ∧
        kneadingPos g c_g = upperItinerary f c b ∧
        kneadingSpace g c_g = omegaSpace (lowerItinerary f c a) (upperItinerary f c b) :=
  exists_dlm_of_isWeakAdmissible
    (hf.isDecreasingLorenzMap.lowerItinerary_zero_eq_one ha)
    (hf.isDecreasingLorenzMap.upperItinerary_zero_eq_two hb)
    hAdm hJump

/-- Converse expansive negative-doubling hole representation for general decreasing Lorenz maps:
if $g$ is a decreasing Lorenz map with kneading pair $(k_-, k_+)$ and addresses
$a = \pi_{-2}(k_-)$, $b = \pi_{-2}(k_+)$, then for $0 < a < 1 / 2 < b < 1$ (as well as in the
canonical degenerate critical case $(k_-, k_+) = (\ell_0, r_0)$ where $a = b = 1 / 2$), $T_{-2}$
with hole $(a, b)$ recovers $\tau_{-2}(a-) = k_-$, $\tau_{-2}(b+) = k_+$,
$\Omega(\tau_{-2}(a-), \tau_{-2}(b+)) = \Omega(k_-, k_+) = \Omega(g)$, and
$h_{\mathrm{top}}(S_{-2}(a, b)) = h_{\mathrm{top}}(g)$. -/
theorem IsDecreasingLorenzMap.edlm_negDoubling_representation {g : ℝ → ℝ} {c : ℝ}
    (hg : IsDecreasingLorenzMap g c) :
    let kNeg := kneadingNeg g c
    let kPos := kneadingPos g c
    let a := piNegTwo kNeg
    let b := piNegTwo kPos
    IsExpansiveDecreasingLorenzMap negDoublingMap (1 / 2) ∧
      (0 < a ∧ a < 1 / 2 ∧ 1 / 2 < b ∧ b < 1 →
        lowerItinerary negDoublingMap (1 / 2) a = kNeg ∧
          upperItinerary negDoublingMap (1 / 2) b = kPos ∧
          omegaSpace (lowerItinerary negDoublingMap (1 / 2) a)
            (upperItinerary negDoublingMap (1 / 2) b) = omegaSpace kNeg kPos ∧
          omegaSpace kNeg kPos = kneadingSpace g c ∧
          completedSubshift negDoublingMap (1 / 2) a b = kneadingSpace g c ∧
          survivorEntropy negDoublingMap (1 / 2) a b = dlmEntropy g c) ∧
      (kNeg = ellZero ∧ kPos = rZero →
        a = 1 / 2 ∧ b = 1 / 2 ∧
          survivorSet negDoublingMap (1 / 2) a b = Icc 0 1 ∧
          lowerItinerary negDoublingMap (1 / 2) (1 / 2) = kNeg ∧
          upperItinerary negDoublingMap (1 / 2) (1 / 2) = kPos ∧
          omegaSpace (lowerItinerary negDoublingMap (1 / 2) (1 / 2))
            (upperItinerary negDoublingMap (1 / 2) (1 / 2)) = omegaSpace kNeg kPos ∧
          omegaSpace kNeg kPos = kneadingSpace g c ∧
          survivorEntropy negDoublingMap (1 / 2) a b = dlmEntropy g c) := by
  intro kNeg kPos a b
  dsimp only [kNeg, kPos, a, b]
  obtain ⟨⟨_, hSpace⟩, hstrict, hdeg⟩ := hg.hole_correspondence
  refine ⟨isExpansiveDecreasingLorenzMap_negDoublingMap,
    fun ⟨ha0, ha_half, hb_half, hb1⟩ ↦ ?_, fun ⟨hkN, hkP⟩ ↦ ?_⟩
  · obtain ⟨ha_eq, hb_eq, _⟩ := hstrict ⟨ha0, ha_half, hb_half, hb1⟩
    have hsub : completedSubshift negDoublingMap (1 / 2)
        (piNegTwo (kneadingNeg g c)) (piNegTwo (kneadingPos g c)) =
        omegaSpace (kneadingNeg g c) (kneadingPos g c) := by
      have h := isExpansiveDecreasingLorenzMap_negDoublingMap.completedSubshift_eq_omegaSpace
        ha0 ha_half hb_half hb1
      rwa [ha_eq, hb_eq] at h
    have hent : survivorEntropy negDoublingMap (1 / 2)
        (piNegTwo (kneadingNeg g c)) (piNegTwo (kneadingPos g c)) = dlmEntropy g c := by
      have h :=
        (isExpansiveDecreasingLorenzMap_negDoublingMap.survivorEntropy_eq_symEntropy_and_negDoubling
          ⟨ha0, ha_half.le⟩ ⟨hb_half.le, hb1⟩).1
      rw [ha_eq, hb_eq, ← hSpace, ← dlmEntropy_eq_symEntropy] at h
      exact h
    exact ⟨ha_eq, hb_eq, by rw [ha_eq, hb_eq], hSpace.symm, hsub.trans hSpace.symm, hent⟩
  · obtain ⟨ha_eq, hb_eq, hlow, hupp, _⟩ := hdeg ⟨hkN, hkP⟩
    have hent : survivorEntropy negDoublingMap (1 / 2)
        (piNegTwo (kneadingNeg g c)) (piNegTwo (kneadingPos g c)) = dlmEntropy g c := by
      rw [ha_eq, hb_eq, survivorEntropy_negDoublingMap_half_half,
        hg.dlmEntropy_eq_symEntropy_omegaSpace, hkN, hkP, symEntropy_omegaSpace_ellZero_rZero]
    refine ⟨ha_eq, hb_eq, by rw [ha_eq, hb_eq, survivorSet_empty_hole],
      hlow.trans hkN.symm, hupp.trans hkP.symm, ?_, hSpace.symm, hent⟩
    rw [hlow, hupp, hkN, hkP]

/-- `fullWeakAdjustPair` fixes any weak-admissible pair $(a, b)$ with $a_0 = 1$ and $b_0 = 2$. -/
@[simp] theorem fullWeakAdjustPair_of_isWeakAdmissible {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hAdm : IsWeakAdmissible a b) :
    fullWeakAdjustPair a b = (a, b) := by
  have ha_self : IsSelfAdmissibleLeft a :=
    ⟨ha0, omegaSpace_anti_left_mono_right (altLe_refl a) (altLe_rZero_of_head_two hb0) hAdm.1⟩
  have hb_self : IsSelfAdmissibleRight b :=
    ⟨hb0, omegaSpace_anti_left_mono_right (altLe_ellZero_of_head_one ha0) (altLe_refl b) hAdm.2⟩
  rw [fullWeakAdjustPair_def, leftSelfAdjust_of_isSelfAdmissibleLeft ha_self,
    rightSelfAdjust_of_isSelfAdmissibleRight hb_self, weakAdjustPair_of_isWeakAdmissible hAdm]

/-- Adjusted decreasing Lorenz realization for holes of expansive decreasing Lorenz maps: if the
adjusted pair $(\mathbf{u}, \mathbf{v}) = \mathrm{fullWeakAdjustPair}(\tau_f(a-), \tau_f(b+))$
satisfies $\sigma(\mathbf{u}) \prec \sigma(\mathbf{v})$, then there exists a decreasing Lorenz map
$g$ with $\Omega(g) = \Omega(\mathbf{u}, \mathbf{v})$, countable symmetric difference with
$\Omega(\tau_f(a-), \tau_f(b+))$, and $h_{\mathrm{top}}(g) = h_{\mathrm{top}}(S_f(a, b))$ (with
exact equality $\Omega(g) = \Omega(\tau_f(a-), \tau_f(b+))$ when $(\tau_f(a-), \tau_f(b+))$ is
already weak-admissible). -/
theorem exists_dlm_of_edlm_hole_fullWeakAdjustPair {f : ℝ → ℝ} {c a b : ℝ}
    (hf : IsExpansiveDecreasingLorenzMap f c)
    (ha : a ∈ Ioc 0 c) (hb : b ∈ Ico c 1)
    (hJump : altLt
      (shift 1 (fullWeakAdjustPair (lowerItinerary f c a) (upperItinerary f c b)).1)
      (shift 1 (fullWeakAdjustPair (lowerItinerary f c a) (upperItinerary f c b)).2)) :
    let ba := lowerItinerary f c a
    let bb := upperItinerary f c b
    let uv := fullWeakAdjustPair ba bb
    ∃ (g : ℝ → ℝ) (c_g : ℝ),
      IsDecreasingLorenzMap g c_g ∧
        kneadingNeg g c_g = uv.1 ∧
        kneadingPos g c_g = uv.2 ∧
        kneadingSpace g c_g = omegaSpace uv.1 uv.2 ∧
        (symmDiff (kneadingSpace g c_g) (omegaSpace ba bb)).Countable ∧
        dlmEntropy g c_g = survivorEntropy f c a b ∧
        (IsWeakAdmissible ba bb → kneadingSpace g c_g = omegaSpace ba bb) := by
  intro ba bb uv
  have hba0 : ba 0 = .one := hf.isDecreasingLorenzMap.lowerItinerary_zero_eq_one ha
  have hbb0 : bb 0 = .two := hf.isDecreasingLorenzMap.upperItinerary_zero_eq_two hb
  obtain ⟨hu0, hv0, _, _, hweak, hcnt⟩ := fullWeakAdjustPair_spec hba0 hbb0
  obtain ⟨g, c_g, hg, hkN, hkP, hsp⟩ := exists_dlm_of_isWeakAdmissible hu0 hv0 hweak hJump
  have hent_sym : symEntropy (omegaSpace uv.1 uv.2) = symEntropy (omegaSpace ba bb) :=
    symEntropy_eq_of_countable_symmDiff
      (isClosed_omegaSpace uv.1 uv.2) (mapsTo_shift_omegaSpace uv.1 uv.2 1)
      (isClosed_omegaSpace ba bb) (mapsTo_shift_omegaSpace ba bb 1) hcnt
  have hent_eq : dlmEntropy g c_g = survivorEntropy f c a b := by
    rw [dlmEntropy_eq_symEntropy, hsp, hent_sym,
      (hf.survivorEntropy_eq_symEntropy_and_negDoubling ha hb).1]
  refine ⟨g, c_g, hg, hkN, hkP, hsp, hsp ▸ hcnt, hent_eq, fun hAdm ↦ ?_⟩
  have huv_eq : uv = (ba, bb) := fullWeakAdjustPair_of_isWeakAdmissible hba0 hbb0 hAdm
  dsimp only [uv] at huv_eq ⊢
  rw [hsp, huv_eq]

/-- Right-endpoint parameter transfer map $\Phi_f(x) = \pi_{-2}(\tau_f(x+))$. -/
noncomputable def paramTransfer (f : ℝ → ℝ) (c x : ℝ) : ℝ :=
  piNegTwo (upperItinerary f c x)

theorem paramTransfer_def (f : ℝ → ℝ) (c x : ℝ) :
    paramTransfer f c x = piNegTwo (upperItinerary f c x) := rfl

@[simp, grind =] theorem paramTransfer_apply (f : ℝ → ℝ) (c x : ℝ) :
    paramTransfer f c x = piNegTwo (upperItinerary f c x) := rfl

/-- At $x = c$, `paramTransfer f c c = piNegTwo (kneadingPos f c)`. -/
theorem paramTransfer_self (f : ℝ → ℝ) (c : ℝ) :
    paramTransfer f c c = piNegTwo (kneadingPos f c) := rfl

/-- On $[0, 1]$, `paramTransfer negDoublingMap (1 / 2)` is the identity. -/
theorem paramTransfer_negDoublingMap {x : ℝ} (hx : x ∈ Icc 0 1) :
    paramTransfer negDoublingMap (1 / 2) x = x :=
  piNegTwo_upperItinerary_negDoublingMap hx

/-- For any decreasing Lorenz map, `paramTransfer f c` is monotone nondecreasing on $[0, 1]$. -/
theorem IsDecreasingLorenzMap.monotoneOn_paramTransfer {f : ℝ → ℝ} {c : ℝ}
    (hf : IsDecreasingLorenzMap f c) :
    MonotoneOn (paramTransfer f c) (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact piNegTwo_mono
      (altLe_trans (hf.altLe_upper_lower_of_lt hx hy hlt) (hf.altLe_lower_upper hy))

/-- Right-continuity of `paramTransfer f c` on $[c, 1)$ (`ContinuousWithinAt` on $[b, \infty)$)
for any decreasing Lorenz map. -/
theorem IsDecreasingLorenzMap.continuousWithinAt_paramTransfer_Ici {f : ℝ → ℝ} {c b : ℝ}
    (hf : IsDecreasingLorenzMap f c) (hb : b ∈ Ico c 1) :
    ContinuousWithinAt (paramTransfer f c) (Ici b) b := by
  have hb0 : b ∈ Ico 0 1 := ⟨hf.c_pos.le.trans hb.1, hb.2⟩
  have htend_upp : Tendsto (upperItinerary f c) (𝓝[>] b) (𝓝 (upperItinerary f c b)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    obtain ⟨δ, hδ, hbδ, w, hw⟩ := hf.exists_Ioo_right_prefixWord_const hb0 (i + 1)
    have h_eval : ∀ z ∈ Ico b (b + δ), prefixWord (upperItinerary f c z) (i + 1) = w := by
      intro z hz
      have hzIco : z ∈ Ico 0 1 := ⟨hb0.1.trans hz.1, hz.2.trans_le hbδ⟩
      have htend := ((continuous_prefixWord (i + 1)).tendsto _).comp
        (hf.tendsto_itinerary_nhdsGT hzIco)
      have hev : ∀ᶠ y in 𝓝[>] z, prefixWord (itinerary f c y) (i + 1) = w := by
        filter_upwards [Ioo_mem_nhdsGT hz.2] with y hy
        exact hw y ⟨hz.1.trans_lt hy.1, hy.2⟩
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    rw [nhds_discrete, tendsto_pure]
    filter_upwards [Ioo_mem_nhdsGT (by linarith : b < b + δ)] with b' hb'
    have heq := (h_eval b' ⟨hb'.1.le, hb'.2⟩).trans (h_eval b ⟨le_rfl, by linarith⟩).symm
    exact prefixWord_eq_iff.mp heq i (Nat.lt_succ_self i)
  rw [ContinuousWithinAt, ← insert_Ioi, nhdsWithin_insert, tendsto_sup]
  exact ⟨tendsto_pure_nhds _ _, continuous_piNegTwo.continuousAt.tendsto.comp htend_upp⟩

/-- For $f \in \mathrm{EDLM}$, `paramTransfer f c` maps $[c, 1)$ into $[1 / 2, 1)$. -/
theorem IsExpansiveDecreasingLorenzMap.mapsTo_paramTransfer {f : ℝ → ℝ} {c : ℝ}
    (hf : IsExpansiveDecreasingLorenzMap f c) :
    MapsTo (paramTransfer f c) (Ico c 1) (Ico (1 / 2) 1) := by
  intro b hb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hq_half, hq_lt, _, _, _⟩ :=
    hf.twoHoles_bounds ⟨hf.isDecreasingLorenzMap.c_pos, le_rfl⟩ hb
  exact ⟨hq_half, hq_lt⟩

/-- Parameter-transferred survivor entropy identity: for $f \in \mathrm{EDLM}$, $a \in (0, c]$,
and $b \in [c, 1)$, setting $m = \pi_{-2}(\tau_f(a-))$, one has
$0 < m \le 1 / 2 \le \Phi_f(b) < 1$ and
$h_{\mathrm{top}}(S_f(a, b)) = h_{\mathrm{top}}(S_{-2}(m, \Phi_f(b)))$. -/
theorem IsExpansiveDecreasingLorenzMap.survivorEntropy_eq_negDoubling_paramTransfer
    {f : ℝ → ℝ} {c a b : ℝ} (hf : IsExpansiveDecreasingLorenzMap f c)
    (ha : a ∈ Ioc 0 c) (hb : b ∈ Ico c 1) :
    survivorEntropy f c a b =
      survivorEntropy negDoublingMap (1 / 2) (piNegTwo (lowerItinerary f c a))
        (paramTransfer f c b) :=
  (hf.survivorEntropy_eq_symEntropy_and_negDoubling ha hb).2.2

end Papers.arxiv_2610_03327
