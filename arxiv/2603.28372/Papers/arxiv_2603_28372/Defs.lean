module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kagan Akcay, MohammadJavad Salehi, Giuseppe
   Caire, "Fairness Scheduling for Coded Caching in Multi-AP Wireless Local Area Networks",
   arXiv:2603.28372 (v1), https://arxiv.org/abs/2603.28372v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.Positivity

/-!
# Multi-AP Wireless Coded Caching System Model and Rate Vector Definitions

Defines the canonical geometric network model, collision-based interference and servability sets,
activation patterns, feasible multicast user subsets, combinatorial transmission slot counts, and
instantaneous delivery rate vectors for multi-AP coded caching over WLANs.

## Main declarations

- `Papers.arxiv_2603_28372.MultiAPNetwork`: multi-AP network with `H` APs and `K` users in
  `EuclideanSpace ℝ (Fin 2)`, radii `rTrans ≤ rInter`, and cache profile assignment into `Fin L`.
- `Papers.arxiv_2603_28372.ActivationPattern`: non-zero binary AP activation patterns.
- `Papers.arxiv_2603_28372.MultiAPNetwork.servableUsers`,
  `Papers.arxiv_2603_28372.MultiAPNetwork.servableUsersByProfile`,
  `Papers.arxiv_2603_28372.MultiAPNetwork.emptyProfileCount`: collision-free user sets per AP
  and cache profile.
- `Papers.arxiv_2603_28372.MultiAPNetwork.IsFeasibleSubset`,
  `Papers.arxiv_2603_28372.PatternSchedule`: feasible multicast subsets and pattern schedules.
- `Papers.arxiv_2603_28372.transmissionSlots`, `Papers.arxiv_2603_28372.instantRate`,
  `Papers.arxiv_2603_28372.scheduleRateVector`: instantaneous delivery rates and vectors.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.28372v1`):
- Section II: `MultiAPNetwork`, collision model conditions (1)-(2).
- Section III-C & III-D (`main.tex:612-708`): `ActivationPattern`, `servableUsers`,
  `servableUsersByProfile`, `emptyProfileCount`, `IsFeasibleSubset`, `PatternSchedule`,
  `transmissionSlots`, `instantRate`, `scheduleRateVector`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_28372

/-- Multi-AP wireless local area network with `H` access points and `K` users placed in `ℝ²`,
transmission radius `rTrans`, interference radius `rInter ≥ rTrans`, and assignment of each user
to one of `L` cache profiles. -/
@[ext]
structure MultiAPNetwork (H K L : ℕ) where
  /-- Spatial coordinates of the `H` access points in `ℝ²`. -/
  apPos : Fin H → EuclideanSpace ℝ (Fin 2)
  /-- Spatial coordinates of the `K` users in `ℝ²`. -/
  userPos : Fin K → EuclideanSpace ℝ (Fin 2)
  /-- Effective transmission radius $r_{\mathrm{trans}} \ge 0$. -/
  rTrans : ℝ
  /-- Interference radius $r_{\mathrm{inter}} \ge r_{\mathrm{trans}}$. -/
  rInter : ℝ
  /-- Cache profile assignment $\mathsf{L}(u_k) \in [L]$ for each user. -/
  cacheAssign : Fin K → Fin L
  /-- Nonnegativity of the transmission radius. -/
  rTrans_nonneg : 0 ≤ rTrans
  /-- Interference radius is at least the transmission radius. -/
  rTrans_le_rInter : rTrans ≤ rInter

/-- A non-zero binary AP activation pattern in `{0,1}^H \ {0}`. -/
@[ext]
structure ActivationPattern (H : ℕ) where
  /-- Activity indicator `true` iff AP `i` transmits in this pattern. -/
  isActive : Fin H → Bool
  /-- At least one AP is active. -/
  exists_active : ∃ i : Fin H, isActive i = true

noncomputable instance instFintypeActivationPattern (H : ℕ) : Fintype (ActivationPattern H) :=
  Fintype.ofEquiv { p : Fin H → Bool // ∃ i : Fin H, p i = true }
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun p ↦ ⟨p.isActive, p.exists_active⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

noncomputable instance instDecidableEqActivationPattern (H : ℕ) :
    DecidableEq (ActivationPattern H) := by
  classical
  exact inferInstance

/-- Exact cardinality of `ActivationPattern H`: `2^H - 1`. -/
theorem card_activationPattern (H : ℕ) :
    Fintype.card (ActivationPattern H) = 2 ^ H - 1 := by
  classical
  let e : ActivationPattern H ≃ { p : Fin H → Bool // ∃ i : Fin H, p i = true } :=
    { toFun := fun p ↦ ⟨p.isActive, p.exists_active⟩
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  have hcomp :
      (Finset.univ.filter fun p : Fin H → Bool ↦ ∃ i : Fin H, p i = true) =
        Finset.univ \ {fun _ : Fin H ↦ false} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩ hfalse
      have := congrFun hfalse i
      simp [hi] at this
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      funext i
      cases hpi : p i with
      | false => rfl
      | true => exact False.elim (hall i hpi)
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_singleton, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

namespace MultiAPNetwork

variable {H K L : ℕ}

/-- Collision-free reception predicate: under activation pattern `p`, user `k` can be served by
AP `i` iff `i` is active, `dist (apPos i) (userPos k) ≤ rTrans`, and every other active AP `i'`
satisfies `rInter < dist (apPos i') (userPos k)`. -/
def canServe (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H) (k : Fin K) : Prop :=
  p i = true ∧ dist (net.apPos i) (net.userPos k) ≤ net.rTrans ∧
    ∀ i' : Fin H, i' ≠ i → p i' = true → net.rInter < dist (net.apPos i') (net.userPos k)

/-- Definitional unfolding of `MultiAPNetwork.canServe`. -/
theorem canServe_def (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H) (k : Fin K) :
    net.canServe p i k =
      (p i = true ∧ dist (net.apPos i) (net.userPos k) ≤ net.rTrans ∧
        ∀ i' : Fin H, i' ≠ i → p i' = true → net.rInter < dist (net.apPos i') (net.userPos k)) :=
  by rfl

/-- Characterization of `MultiAPNetwork.canServe`. -/
@[simp, grind =]
theorem canServe_iff (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H) (k : Fin K) :
    net.canServe p i k ↔
      p i = true ∧ dist (net.apPos i) (net.userPos k) ≤ net.rTrans ∧
        ∀ i' : Fin H, i' ≠ i → p i' = true → net.rInter < dist (net.apPos i') (net.userPos k) :=
  by rw [canServe_def]

/-- If user `k` can be served by both AP `i₁` and AP `i₂` under pattern `p`, then `i₁ = i₂`. -/
theorem eq_of_canServe (net : MultiAPNetwork H K L) {p : Fin H → Bool} {i₁ i₂ : Fin H}
    {k : Fin K} (h₁ : net.canServe p i₁ k) (h₂ : net.canServe p i₂ k) : i₁ = i₂ := by
  by_contra hne
  have hlt := h₁.2.2 i₂ (Ne.symm hne) h₂.1
  have hle := h₂.2.1
  linarith [net.rTrans_le_rInter]

/-- Turning off active APs weakly expands servable sets: if `p' ≤ p` pointwise and `p' i = true`,
then `net.canServe p i k → net.canServe p' i k`. -/
theorem canServe_mono_pattern (net : MultiAPNetwork H K L) {p p' : Fin H → Bool}
    (hle : ∀ i', p' i' = true → p i' = true) {i : Fin H} (hi' : p' i = true) {k : Fin K}
    (hk : net.canServe p i k) : net.canServe p' i k :=
  ⟨hi', hk.2.1, fun i' hne hi'p ↦ hk.2.2 i' hne (hle i' hi'p)⟩

/-- The finite set $\mathcal{U}_i$ of users servable by AP `i` under activation pattern `p`. -/
noncomputable def servableUsers (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H) :
    Finset (Fin K) := by
  classical
  exact Finset.univ.filter fun k ↦ net.canServe p i k

/-- Membership characterization for `servableUsers`. -/
@[simp, grind =]
theorem mem_servableUsers_iff (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H)
    (k : Fin K) : k ∈ net.servableUsers p i ↔ net.canServe p i k := by
  classical
  unfold servableUsers
  simp

/-- Distinct APs have disjoint servable user sets under any activation pattern `p`. -/
theorem servableUsers_disjoint (net : MultiAPNetwork H K L) (p : Fin H → Bool) {i₁ i₂ : Fin H}
    (hne : i₁ ≠ i₂) : Disjoint (net.servableUsers p i₁) (net.servableUsers p i₂) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_servableUsers_iff] at hk₁ hk₂
  exact hne (net.eq_of_canServe hk₁ hk₂)

/-- Servable users $\mathcal{U}_i^l$ of AP `i` under pattern `p` assigned to cache profile `l`. -/
noncomputable def servableUsersByProfile (net : MultiAPNetwork H K L) (p : Fin H → Bool)
    (i : Fin H) (l : Fin L) : Finset (Fin K) :=
  (net.servableUsers p i).filter fun k ↦ net.cacheAssign k = l

/-- Definitional unfolding of `MultiAPNetwork.servableUsersByProfile`. -/
theorem servableUsersByProfile_def (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H)
    (l : Fin L) :
    net.servableUsersByProfile p i l =
      (net.servableUsers p i).filter fun k ↦ net.cacheAssign k = l := by
  rfl

/-- Membership characterization for `servableUsersByProfile`. -/
@[simp, grind =]
theorem mem_servableUsersByProfile_iff (net : MultiAPNetwork H K L) (p : Fin H → Bool)
    (i : Fin H) (l : Fin L) (k : Fin K) :
    k ∈ net.servableUsersByProfile p i l ↔
      k ∈ net.servableUsers p i ∧ net.cacheAssign k = l := by
  rw [servableUsersByProfile_def, Finset.mem_filter]

/-- Number $\mathsf{l}(i)$ of cache profiles `l : Fin L` with empty
`servableUsersByProfile p i l`. -/
noncomputable def emptyProfileCount (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H) :
    ℕ :=
  (Finset.univ.filter fun l : Fin L ↦ net.servableUsersByProfile p i l = ∅).card

/-- Definitional unfolding of `MultiAPNetwork.emptyProfileCount`. -/
theorem emptyProfileCount_def (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H) :
    net.emptyProfileCount p i =
      (Finset.univ.filter fun l : Fin L ↦ net.servableUsersByProfile p i l = ∅).card := by
  rfl

/-- `L - emptyProfileCount p i` equals the number of nonempty profile buckets
`servableUsersByProfile p i l`. -/
theorem card_nonemptyProfiles_eq (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H) :
    (Finset.univ.filter fun l : Fin L ↦ (net.servableUsersByProfile p i l).Nonempty).card =
      L - net.emptyProfileCount p i := by
  rw [emptyProfileCount_def]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
    (p := fun l : Fin L ↦ (net.servableUsersByProfile p i l).Nonempty)
  have hnot :
      (Finset.univ.filter fun l : Fin L ↦ ¬(net.servableUsersByProfile p i l).Nonempty) =
        Finset.univ.filter fun l : Fin L ↦ net.servableUsersByProfile p i l = ∅ := by
    ext l
    simp [Finset.not_nonempty_iff_eq_empty]
  rw [hnot, Finset.card_univ, Fintype.card_fin] at hpart
  omega

/-- A subset `V ⊆ Fin K` is a feasible multicast user group for AP `i` under pattern `p` if it is
nonempty, contained in `servableUsers p i`, and `cacheAssign` is injective on `V`. -/
def IsFeasibleSubset (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H)
    (V : Finset (Fin K)) : Prop :=
  V.Nonempty ∧ V ⊆ net.servableUsers p i ∧ Set.InjOn net.cacheAssign (V : Set (Fin K))

/-- Definitional unfolding of `MultiAPNetwork.IsFeasibleSubset`. -/
theorem isFeasibleSubset_def (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H)
    (V : Finset (Fin K)) :
    net.IsFeasibleSubset p i V =
      (V.Nonempty ∧ V ⊆ net.servableUsers p i ∧ Set.InjOn net.cacheAssign (V : Set (Fin K))) := by
  rfl

/-- Characterization of `MultiAPNetwork.IsFeasibleSubset`. -/
@[simp, grind =]
theorem isFeasibleSubset_iff (net : MultiAPNetwork H K L) (p : Fin H → Bool) (i : Fin H)
    (V : Finset (Fin K)) :
    net.IsFeasibleSubset p i V ↔
      V.Nonempty ∧ V ⊆ net.servableUsers p i ∧ Set.InjOn net.cacheAssign (V : Set (Fin K)) := by
  rw [isFeasibleSubset_def]

/-- Every feasible subset has cardinality at most `L - emptyProfileCount p i` (and hence `≤ L`). -/
theorem IsFeasibleSubset.card_le (net : MultiAPNetwork H K L) {p : Fin H → Bool} {i : Fin H}
    {V : Finset (Fin K)} (hV : net.IsFeasibleSubset p i V) :
    V.card ≤ L - net.emptyProfileCount p i := by
  have hinj : Set.InjOn net.cacheAssign (V : Set (Fin K)) := hV.2.2
  have himg_card : (V.image net.cacheAssign).card = V.card :=
    Finset.card_image_of_injOn hinj
  have himg_sub :
      V.image net.cacheAssign ⊆
        Finset.univ.filter fun l : Fin L ↦ (net.servableUsersByProfile p i l).Nonempty := by
    intro l hl
    obtain ⟨k, hkV, rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, (mem_servableUsersByProfile_iff ..).mpr
      ⟨hV.2.1 hkV, rfl⟩⟩⟩
  rw [← himg_card, ← card_nonemptyProfiles_eq]
  exact Finset.card_le_card himg_sub

/-- Every feasible subset has cardinality at most `L`. -/
theorem IsFeasibleSubset.card_le_L (net : MultiAPNetwork H K L) {p : Fin H → Bool} {i : Fin H}
    {V : Finset (Fin K)} (hV : net.IsFeasibleSubset p i V) : V.card ≤ L :=
  hV.card_le.trans (Nat.sub_le L _)

end MultiAPNetwork

/-- A valid scheduling choice for an activation pattern `p` picks a nonempty feasible multicast
subset `subset i` for every active AP `i` (`p.isActive i = true`). -/
@[ext]
structure PatternSchedule {H K L : ℕ} (net : MultiAPNetwork H K L) (p : ActivationPattern H) where
  /-- Feasible multicast subset assigned to each active AP. -/
  subset : { i : Fin H // p.isActive i = true } → Finset (Fin K)
  /-- Each chosen subset satisfies `MultiAPNetwork.IsFeasibleSubset`. -/
  feasible : ∀ i : { i : Fin H // p.isActive i = true },
    net.IsFeasibleSubset p.isActive i.1 (subset i)

noncomputable instance instFintypePatternSchedule {H K L : ℕ} (net : MultiAPNetwork H K L)
    (p : ActivationPattern H) : Fintype (PatternSchedule net p) := by
  classical
  refine Fintype.ofEquiv
    (∀ i : { i : Fin H // p.isActive i = true },
      { V : Finset (Fin K) // net.IsFeasibleSubset p.isActive i.1 V })
    { toFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
      invFun := fun s i ↦ ⟨s.subset i, s.feasible i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Number of coded transmission slots $\mathsf{n}(\mathcal{V}_i) = \binom{L}{t+1} -
\binom{L - m}{t+1}$ required to serve a feasible subset of cardinality `m`. -/
def transmissionSlots (L t m : ℕ) : ℕ :=
  L.choose (t + 1) - (L - m).choose (t + 1)

/-- Definitional unfolding of `transmissionSlots`. -/
theorem transmissionSlots_def (L t m : ℕ) :
    transmissionSlots L t m = L.choose (t + 1) - (L - m).choose (t + 1) := by
  rfl

/-- Instantaneous per-user delivery rate
$r(\mathcal{V}_i) = \binom{L}{t} / \mathsf{n}(|\mathcal{V}_i|)$
for a feasible multicast subset of size `m`. -/
noncomputable def instantRate (L t m : ℕ) : ℝ :=
  (L.choose t : ℝ) / (transmissionSlots L t m : ℝ)

/-- Definitional unfolding of `instantRate`. -/
theorem instantRate_def (L t m : ℕ) :
    instantRate L t m = (L.choose t : ℝ) / (transmissionSlots L t m : ℝ) := by
  rfl

/-- Instantaneous delivery rate vector $\mathbf{r}(j,s) \in \mathbb{R}^K$ determined by
activation pattern `p` and schedule `sched`, assigning `instantRate L t (sched.subset i).card`
to each user `k ∈ sched.subset i` (for the unique active `i` serving `k`) and `0` elsewhere. -/
noncomputable def scheduleRateVector {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ)
    (p : ActivationPattern H) (sched : PatternSchedule net p) : Fin K → ℝ := fun k ↦
  ∑ i : { i : Fin H // p.isActive i = true },
    if k ∈ sched.subset i then instantRate L t (sched.subset i).card else 0

/-- Definitional unfolding of `scheduleRateVector`. -/
theorem scheduleRateVector_def {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ)
    (p : ActivationPattern H) (sched : PatternSchedule net p) :
    scheduleRateVector net t p sched = fun k ↦
      ∑ i : { i : Fin H // p.isActive i = true },
        if k ∈ sched.subset i then instantRate L t (sched.subset i).card else 0 := by
  rfl

/-- If user `k` belongs to the chosen subset `sched.subset i` of active AP `i`, then
`scheduleRateVector net t p sched k = instantRate L t (sched.subset i).card`. -/
theorem scheduleRateVector_apply_of_mem {H K L : ℕ} {net : MultiAPNetwork H K L} {t : ℕ}
    {p : ActivationPattern H} {sched : PatternSchedule net p}
    {i : { i : Fin H // p.isActive i = true }} {k : Fin K} (hk : k ∈ sched.subset i) :
    scheduleRateVector net t p sched k = instantRate L t (sched.subset i).card := by
  classical
  rw [scheduleRateVector_def]
  change (∑ i' : { i' : Fin H // p.isActive i' = true },
      if k ∈ sched.subset i' then instantRate L t (sched.subset i').card else 0) =
    instantRate L t (sched.subset i).card
  rw [Finset.sum_eq_single i]
  · simp [hk]
  · intro i' _ hne
    have hdisj : Disjoint (net.servableUsers p.isActive i.1) (net.servableUsers p.isActive i'.1) :=
      net.servableUsers_disjoint p.isActive (fun heq ↦ hne (Subtype.ext heq.symm))
    have hki : k ∈ net.servableUsers p.isActive i.1 := (sched.feasible i).2.1 hk
    have hnot : k ∉ sched.subset i' := fun hmem ↦
      Finset.disjoint_left.mp hdisj hki ((sched.feasible i').2.1 hmem)
    simp [hnot]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- If user `k` belongs to no active AP's chosen subset `sched.subset i`, then
`scheduleRateVector net t p sched k = 0`. -/
theorem scheduleRateVector_apply_of_notMem {H K L : ℕ} {net : MultiAPNetwork H K L} {t : ℕ}
    {p : ActivationPattern H} {sched : PatternSchedule net p} {k : Fin K}
    (hk : ∀ i : { i : Fin H // p.isActive i = true }, k ∉ sched.subset i) :
    scheduleRateVector net t p sched k = 0 := by
  classical
  rw [scheduleRateVector_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [hk i]

/-- Every entry of `scheduleRateVector net t p sched` is nonnegative. -/
theorem scheduleRateVector_nonneg {H K L : ℕ} (net : MultiAPNetwork H K L) (t : ℕ)
    (p : ActivationPattern H) (sched : PatternSchedule net p) (k : Fin K) :
    0 ≤ scheduleRateVector net t p sched k := by
  rw [scheduleRateVector_def]
  exact Finset.sum_nonneg fun i _ ↦ by
    split_ifs
    · rw [instantRate_def]; positivity
    · exact le_rfl

end Papers.arxiv_2603_28372
