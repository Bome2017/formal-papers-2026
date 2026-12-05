module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Hoa T. Vu, "Nearly Optimal Bounds
   for Computing Decision Tree Splits in Data Streams", arXiv:2604.20394,
   https://arxiv.org/abs/2604.20394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2604_20394.Defs
public import Papers.arxiv_2604_20394.DyadicCountMin
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Pass Reservoir Sampling and Candidate Split Quality

Unconditional Lean 4 formalization of Vitter's Algorithm R reservoir sampling, the heavy-interval
hitting guarantee (Lemma `lem:heavy-hit`), and the candidate split quality bound
(Lemma `lem:candidate-quality`) from `arXiv:2604.20394` (Section 2.1 and Appendix A).

## Main definitions

* `ReservoirSeed`, `ReservoirState`, `reservoirAlg`, `reservoirRandom`: one-pass reservoir
  sampling algorithm of size `K` on streams of length at most `mMax`.
* `HeavyHitEvent`: every interval `(a, b] ⊆ [N]` with more than `τ m` stream items contains at
  least one sampled item in the final reservoir.
* `candidateSplits`: candidate split set `S = {0, N} ∪ {x, x - 1 : (x, y) ∈ reservoir, x > 1}`.
* `reservoirBits`: bit budget `⌈log₂(m + 1)⌉ + K * ⌈log₂(N * (M + 1) + 1)⌉`.

## Main results

* `reservoir_uniform_kSubset`: after reading `m ≥ K` items, the reservoir index set is uniformly
  distributed over all `C(m, K)` `K`-element subsets of `Fin m`.
* `reservoir_miss_prob_le`: probability that the reservoir misses a `t`-element subset is at most
  `(1 - t / m) ^ K`.
* `reservoir_heavyHit_errorProb_le`: Lemma `lem:heavy-hit` (failure probability at most
  `N² * exp(-K * τ)`, hence at most `1 / N²` when `K ≥ 4 * log N / τ`).
* `exists_candidate_loss_le_of_heavyHit`, `reservoir_candidateQuality_errorProb_le`:
  Lemma `lem:candidate-quality` (`∃ j ∈ S, L(j) ≤ OPT + ε / 16`).
* `reservoir_spaceLE`: `SpaceLE` memory bound for the reservoir sampler.
-/

public section

namespace Papers.arxiv_2604_20394

open Cslib Cslib.Probability Cslib.Streaming Finset

/-! ### Reservoir Sampling Algorithm (Vitter's Algorithm R) -/

/-- Random seed tape for one-pass reservoir sampling on streams of length at most `mMax`:
at 0-based arrival step `t`, draws `r_t ∈ {0, …, t}` uniformly. -/
abbrev ReservoirSeed (mMax : ℕ) : Type := (t : Fin mMax) → Fin (t.val + 1)

/-- Memory state of a size-`K` reservoir sampler: items seen so far and `K` optional slots. -/
abbrev ReservoirState (α : Type*) (K : ℕ) : Type _ := ℕ × (Fin K → Option α)

/-- Deterministic one-pass reservoir sampling algorithm for a fixed seed tape `ω`. -/
def reservoirAlg {α : Type*} (K mMax : ℕ) (ω : ReservoirSeed mMax) :
    Algorithm (ReservoirState α K) α (Fin K → Option α) where
  init := (0, fun _ ↦ none)
  update := fun (t, buf) a ↦
    if ht : t < K then
      (t + 1, Function.update buf ⟨t, ht⟩ (some a))
    else if hm : t < mMax then
      let r := (ω ⟨t, hm⟩).val
      if hr : r < K then
        (t + 1, Function.update buf ⟨r, hr⟩ (some a))
      else (t + 1, buf)
    else (t + 1, buf)
  output := Prod.snd

/-- Randomized one-pass reservoir sampling algorithm with uniform seed tape. -/
noncomputable def reservoirRandom (α : Type*) (K mMax : ℕ) :
    Randomized (ReservoirState α K) α (Fin K → Option α) :=
  (PMF.uniformOfFintype (ReservoirSeed mMax)).map (reservoirAlg K mMax)

/-! ### Index-Tracking Coupling and Exact Uniformity over `K`-Subsets -/

/-- Index-tracking transition of reservoir sampling on stream lengths `m ≤ mMax`. -/
def reservoirIdx (K mMax : ℕ) (ω : ReservoirSeed mMax) :
    (m : ℕ) → m ≤ mMax → Fin K → Option (Fin m)
  | 0, _ => fun _ ↦ none
  | m + 1, hm =>
    let prev : Fin K → Option (Fin (m + 1)) :=
      fun j ↦ (reservoirIdx K mMax ω m (Nat.le_of_succ_le hm) j).map Fin.castSucc
    if hK : m < K then
      Function.update prev ⟨m, hK⟩ (some (Fin.last m))
    else
      let r := (ω ⟨m, hm⟩).val
      if hr : r < K then
        Function.update prev ⟨r, hr⟩ (some (Fin.last m))
      else prev

private theorem reservoirIdx_cast_len {K mMax : ℕ} (ω : ReservoirSeed mMax)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (h₁ : m₁ ≤ mMax) (h₂ : m₂ ≤ mMax) (j : Fin K) :
    (reservoirIdx K mMax ω m₁ h₁ j).map (Fin.cast h) = reservoirIdx K mMax ω m₂ h₂ j := by
  subst h
  cases reservoirIdx K mMax ω m₁ h₁ j <;> rfl

/-- After reading a stream `s` of length `m ≤ mMax`, `reservoirAlg` stores exact items at the
indices given by `reservoirIdx`. -/
theorem state_reservoirAlg {α : Type*} (K mMax : ℕ) (ω : ReservoirSeed mMax)
    (s : List α) (hs : s.length ≤ mMax) :
    (reservoirAlg K mMax ω).state s =
      (s.length, fun j ↦ (reservoirIdx K mMax ω s.length hs j).map fun idx ↦ s.get idx) := by
  induction s using List.reverseRecOn with
  | nil =>
    simp [Algorithm.state, Algorithm.stateFrom, reservoirAlg, reservoirIdx]
  | append_singleton s a ih =>
    have hs' : s.length ≤ mMax := by
      simp only [List.length_append, List.length_singleton] at hs; omega
    have hih := ih hs'
    have hlen : (s ++ [a]).length = s.length + 1 := by simp
    rw [Algorithm.state_append, hih]
    change (reservoirAlg K mMax ω).update _ a = _
    have hget_cast : ∀ idx : Fin s.length,
        (s ++ [a]).get (idx.castSucc.cast hlen.symm) = s.get idx := by
      intro idx
      simp [List.getElem_append_left idx.isLt]
    have hget_last : (s ++ [a]).get ((Fin.last s.length).cast hlen.symm) = a := by
      simp
    have hidx_eq : ∀ j : Fin K,
        ((reservoirIdx K mMax ω (s ++ [a]).length hs j).map fun idx ↦ (s ++ [a]).get idx) =
        ((reservoirIdx K mMax ω (s.length + 1) (by omega) j).map fun idx ↦
          (s ++ [a]).get (idx.cast hlen.symm)) := by
      intro j
      rw [← reservoirIdx_cast_len ω hlen.symm (by omega) hs j, Option.map_map]
      rfl
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp only [reservoirAlg, List.length_append, List.length_singleton]
      split_ifs <;> rfl
    · dsimp only
      rw [hidx_eq j]
      simp only [reservoirAlg, reservoirIdx]
      by_cases hK : s.length < K
      · rw [dite_eq_left hK, dite_eq_left hK]
        by_cases hj : j = ⟨s.length, hK⟩
        · subst hj
          simp [Function.update_self]
        · simp only [Function.update_of_ne hj, Option.map_map]
          cases h : reservoirIdx K mMax ω s.length hs' j with
          | none => rfl
          | some idx => exact congrArg some (hget_cast idx).symm
      · rw [dite_eq_right hK, dite_eq_right hK, dite_eq_left (by omega : s.length < mMax)]
        by_cases hr : (ω ⟨s.length, by omega⟩).val < K
        · rw [dite_eq_left hr, dite_eq_left hr]
          by_cases hj : j = ⟨(ω ⟨s.length, by omega⟩).val, hr⟩
          · subst hj
            simp [Function.update_self]
          · simp only [Function.update_of_ne hj, Option.map_map]
            cases h : reservoirIdx K mMax ω s.length hs' j with
            | none => rfl
            | some idx => exact congrArg some (hget_cast idx).symm
        · rw [dite_eq_right hr, dite_eq_right hr]
          dsimp only
          cases h : reservoirIdx K mMax ω s.length hs' j with
          | none => rfl
          | some idx => exact congrArg some (hget_cast idx).symm

/-- When `m ≤ K`, every stream index `i : Fin m` is stored deterministically in slot `i`. -/
theorem reservoirIdx_of_le {K mMax : ℕ} (ω : ReservoirSeed mMax) :
    ∀ (m : ℕ) (hmK : m ≤ K) (hm : m ≤ mMax) (i : Fin m),
      reservoirIdx K mMax ω m hm ⟨i.val, lt_of_lt_of_le i.isLt hmK⟩ = some i
  | 0, _, _, i => Fin.elim0 i
  | m + 1, hmK, hm, i => by
    have hK : m < K := Nat.lt_of_succ_le hmK
    simp only [reservoirIdx, dite_eq_left hK]
    by_cases hi : i.val = m
    · have hslot : (⟨i.val, lt_of_lt_of_le i.isLt hmK⟩ : Fin K) = ⟨m, hK⟩ := Fin.ext hi
      rw [hslot, Function.update_self]
      exact congrArg some (Fin.ext hi.symm)
    · have hilt : i.val < m := by omega
      have hne : (⟨i.val, lt_of_lt_of_le i.isLt hmK⟩ : Fin K) ≠ ⟨m, hK⟩ := fun h ↦
        hi (congrArg Fin.val h)
      rw [Function.update_of_ne hne,
        reservoirIdx_of_le ω m (Nat.le_of_succ_le hmK) (Nat.le_of_succ_le hm) ⟨i.val, hilt⟩]
      rfl

/-- One step of the reservoir embedding on `Fin K ↪ Fin m`: if `r < K`, replace slot `r` by
`Fin.last m`; otherwise keep all existing slots shifted by `Fin.castSucc`. -/
def stepEmb {K m : ℕ} (f : Fin K ↪ Fin m) (r : Fin (m + 1)) : Fin K ↪ Fin (m + 1) where
  toFun j := if r.val = j.val then Fin.last m else (f j).castSucc
  inj' := by
    intro j₁ j₂ h
    dsimp only at h
    by_cases h1 : r.val = j₁.val <;> by_cases h2 : r.val = j₂.val
    · exact Fin.ext (h1.symm.trans h2)
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      have hval := congrArg Fin.val h
      simp only [Fin.val_last, Fin.val_castSucc] at hval
      exact absurd hval (ne_of_gt (f j₂).isLt)
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      have hval := congrArg Fin.val h
      simp only [Fin.val_last, Fin.val_castSucc] at hval
      exact absurd hval (ne_of_lt (f j₁).isLt)
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      exact f.injective (Fin.castSucc_injective m h)

private theorem stepEmb_apply {K m : ℕ} (f : Fin K ↪ Fin m) (r : Fin (m + 1)) (j : Fin K) :
    stepEmb f r j = if r.val = j.val then Fin.last m else (f j).castSucc := rfl

/-- Reservoir index embedding after `m = K + d` arrivals (`K + d ≤ mMax`). -/
def reservoirEmbAdd (K mMax : ℕ) (ω : ReservoirSeed mMax) :
    (d : ℕ) → K + d ≤ mMax → Fin K ↪ Fin (K + d)
  | 0, _ => Function.Embedding.refl (Fin K)
  | d + 1, hd =>
    stepEmb (reservoirEmbAdd K mMax ω d (Nat.le_of_succ_le hd)) (ω ⟨K + d, hd⟩)

/-- `reservoirIdx` agrees with `some ∘ reservoirEmbAdd` for `m = K + d`. -/
theorem reservoirIdx_eq_some_embAdd {K mMax : ℕ} (ω : ReservoirSeed mMax) :
    ∀ (d : ℕ) (hd : K + d ≤ mMax) (j : Fin K),
      reservoirIdx K mMax ω (K + d) hd j = some (reservoirEmbAdd K mMax ω d hd j)
  | 0, hd, j => by
    have h := reservoirIdx_of_le ω K le_rfl hd j
    simpa [reservoirEmbAdd] using h
  | d + 1, hd, j => by
    have hnot : ¬(K + d < K) := by omega
    have hih := reservoirIdx_eq_some_embAdd ω d (Nat.le_of_succ_le hd)
    change (if hK : K + d < K then _ else
      if hr : (ω ⟨K + d, hd⟩).val < K then
        Function.update
          (fun j ↦ (reservoirIdx K mMax ω (K + d) (Nat.le_of_succ_le hd) j).map Fin.castSucc)
          ⟨(ω ⟨K + d, hd⟩).val, hr⟩ (some (Fin.last (K + d)))
      else fun j ↦ (reservoirIdx K mMax ω (K + d) (Nat.le_of_succ_le hd) j).map Fin.castSucc) j =
      some (stepEmb (reservoirEmbAdd K mMax ω d (Nat.le_of_succ_le hd)) (ω ⟨K + d, hd⟩) j)
    rw [dite_eq_right hnot, stepEmb_apply]
    by_cases hr : (ω ⟨K + d, hd⟩).val < K
    · rw [dite_eq_left hr]
      by_cases hj : (ω ⟨K + d, hd⟩).val = j.val
      · have hjeq : j = ⟨(ω ⟨K + d, hd⟩).val, hr⟩ := Fin.ext hj.symm
        rw [hjeq, Function.update_self, ite_eq_left rfl]
      · have hjne : j ≠ ⟨(ω ⟨K + d, hd⟩).val, hr⟩ := fun h ↦ hj (congrArg Fin.val h).symm
        rw [Function.update_of_ne hjne, ite_eq_right hj, hih j]
        rfl
    · rw [dite_eq_right hr, ite_eq_right (by omega : (ω ⟨K + d, hd⟩).val ≠ j.val), hih j]
      rfl

/-- Unordered `K`-element index subset currently held in the reservoir after `K + d` items. -/
def reservoirSetAdd (K mMax : ℕ) (ω : ReservoirSeed mMax) (d : ℕ) (hd : K + d ≤ mMax) :
    Finset (Fin (K + d)) :=
  Finset.univ.image (reservoirEmbAdd K mMax ω d hd)

theorem card_reservoirSetAdd (K mMax : ℕ) (ω : ReservoirSeed mMax) (d : ℕ) (hd : K + d ≤ mMax) :
    (reservoirSetAdd K mMax ω d hd).card = K := by
  rw [reservoirSetAdd, Finset.card_image_of_injective _ (reservoirEmbAdd K mMax ω d hd).injective,
    Finset.card_univ, Fintype.card_fin]

/-- `reservoirEmbAdd K mMax ω d hd` depends only on coordinates `t < K + d` of `ω`. -/
private theorem reservoirEmbAdd_congr {K mMax : ℕ} {ω₁ ω₂ : ReservoirSeed mMax} :
    ∀ (d : ℕ) (hd : K + d ≤ mMax),
      (∀ t : Fin mMax, t.val < K + d → ω₁ t = ω₂ t) →
      reservoirEmbAdd K mMax ω₁ d hd = reservoirEmbAdd K mMax ω₂ d hd
  | 0, _, _ => rfl
  | d + 1, hd, hcongr => by
    simp only [reservoirEmbAdd]
    rw [reservoirEmbAdd_congr d (Nat.le_of_succ_le hd) (fun t ht ↦ hcongr t (by omega)),
      hcongr ⟨K + d, hd⟩ (by change K + d < K + (d + 1); omega)]

/-- Characterization of the image of `stepEmb f r` when `Fin.last m ∉ T`. -/
private theorem image_stepEmb_eq_of_notMem {K m : ℕ} (f : Fin K ↪ Fin m) (r : Fin (m + 1))
    {T : Finset (Fin (m + 1))} (hlast : Fin.last m ∉ T) :
    Finset.univ.image (stepEmb f r) = T ↔
      Finset.univ.image f = Finset.univ.filter (fun x : Fin m ↦ x.castSucc ∈ T) ∧ K ≤ r.val := by
  constructor
  · intro h
    have hK : K ≤ r.val := by
      by_contra hlt
      push Not at hlt
      have hmem : Fin.last m ∈ Finset.univ.image (stepEmb f r) := by
        refine Finset.mem_image.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, ?_⟩
        rw [stepEmb_apply, ite_eq_left rfl]
      exact hlast (h ▸ hmem)
    refine ⟨?_, hK⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      rw [← h]
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      rw [stepEmb_apply, ite_eq_right (by omega : r.val ≠ j.val)]
    · intro hx
      rw [← h, Finset.mem_image] at hx
      rcases hx with ⟨j, -, hj⟩
      rw [stepEmb_apply, ite_eq_right (by omega : r.val ≠ j.val)] at hj
      exact ⟨j, Fin.castSucc_injective m hj⟩
  · rintro ⟨himg, hK⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      rw [stepEmb_apply, ite_eq_right (by omega : r.val ≠ j.val)]
      have hmem : f j ∈ Finset.univ.filter (fun x : Fin m ↦ x.castSucc ∈ T) := by
        rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
      exact (Finset.mem_filter.mp hmem).2
    · intro hy
      have hne : y ≠ Fin.last m := fun h ↦ hlast (h ▸ hy)
      obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      have hx : x ∈ Finset.univ.image f := by rw [himg]; simp [hy]
      rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
      refine ⟨j, ?_⟩
      rw [stepEmb_apply, ite_eq_right (by omega : r.val ≠ j.val)]

/-- Characterization of the image of `stepEmb f r` when `Fin.last m ∈ T`. -/
private theorem image_stepEmb_eq_of_mem {K m : ℕ} (f : Fin K ↪ Fin m) (r : Fin (m + 1))
    {T : Finset (Fin (m + 1))} (hlast : Fin.last m ∈ T) :
    Finset.univ.image (stepEmb f r) = T ↔
      ∃ hr : r.val < K,
        let T' : Finset (Fin m) := Finset.univ.filter (fun x : Fin m ↦ x.castSucc ∈ T)
        f ⟨r.val, hr⟩ ∉ T' ∧ Finset.univ.image f = insert (f ⟨r.val, hr⟩) T' := by
  let T' : Finset (Fin m) := Finset.univ.filter (fun x : Fin m ↦ x.castSucc ∈ T)
  constructor
  · intro h
    have hr : r.val < K := by
      have hmem : Fin.last m ∈ Finset.univ.image (stepEmb f r) := h.symm ▸ hlast
      rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
      rw [stepEmb_apply] at hj
      by_cases heq : r.val = j.val
      · exact heq ▸ j.isLt
      · rw [ite_eq_right heq] at hj
        exact absurd (congrArg Fin.val hj) (ne_of_lt (f j).isLt)
    refine ⟨hr, ?_, ?_⟩
    · intro hmem
      have hcast : (f ⟨r.val, hr⟩).castSucc ∈ T := (Finset.mem_filter.mp hmem).2
      rw [← h, Finset.mem_image] at hcast
      rcases hcast with ⟨j, -, hj⟩
      rw [stepEmb_apply] at hj
      by_cases heq : r.val = j.val
      · rw [ite_eq_left heq] at hj
        exact absurd (congrArg Fin.val hj) (ne_of_gt (f ⟨r.val, hr⟩).isLt)
      · rw [ite_eq_right heq] at hj
        have hjeq := f.injective (Fin.castSucc_injective m hj)
        exact heq (congrArg Fin.val hjeq).symm
    · ext x
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases heq : r.val = j.val
        · exact Or.inl (congrArg f (Fin.ext heq.symm))
        · right
          rw [← h]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [stepEmb_apply, ite_eq_right heq]⟩
      · rintro (rfl | hx)
        · exact ⟨⟨r.val, hr⟩, rfl⟩
        · rw [← h, Finset.mem_image] at hx
          rcases hx with ⟨j, -, hj⟩
          rw [stepEmb_apply] at hj
          by_cases heq : r.val = j.val
          · rw [ite_eq_left heq] at hj
            exact absurd (congrArg Fin.val hj) (ne_of_gt x.isLt)
          · rw [ite_eq_right heq] at hj
            exact ⟨j, Fin.castSucc_injective m hj⟩
  · rintro ⟨hr, hnot, himg⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      rw [stepEmb_apply]
      by_cases heq : r.val = j.val
      · rwa [ite_eq_left heq]
      · rw [ite_eq_right heq]
        have hmem : f j ∈ insert (f ⟨r.val, hr⟩) T' := by
          rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
        rcases Finset.mem_insert.mp hmem with hfj | hfj
        · exact absurd (congrArg Fin.val (f.injective hfj)).symm heq
        · exact (Finset.mem_filter.mp hfj).2
    · intro hy
      by_cases hyl : y = Fin.last m
      · subst hyl
        exact ⟨⟨r.val, hr⟩, by rw [stepEmb_apply, ite_eq_left rfl]⟩
      · obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr hyl
        have hxT' : x ∈ T' := by simp [T', hy]
        have hximg : x ∈ Finset.univ.image f := by rw [himg]; exact Finset.mem_insert_of_mem hxT'
        rcases Finset.mem_image.mp hximg with ⟨j, -, rfl⟩
        have hne : r.val ≠ j.val := by
          intro heq
          have hj : j = ⟨r.val, hr⟩ := Fin.ext heq.symm
          exact hnot (hj ▸ hxT')
        exact ⟨j, by rw [stepEmb_apply, ite_eq_right hne]⟩

/-- **Exact Uniformity of Vitter's Algorithm R (`arXiv:2604.20394`, Proof of `lem:heavy-hit`,
L1229–1230)**: after reading `m = K + d` stream items, every `K`-element subset `T ⊆ Fin (K + d)`
is attained by the exact same fraction `1 / C(K + d, K)` of seed tapes `ω : ReservoirSeed mMax`. -/
theorem card_filter_reservoirSetAdd_eq {K mMax : ℕ} :
    ∀ (d : ℕ) (hd : K + d ≤ mMax) (T : Finset (Fin (K + d))),
      T.card = K →
      (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
        reservoirSetAdd K mMax ω d hd = T).card * (K + d).choose K =
        Fintype.card (ReservoirSeed mMax)
  | 0, hd, T, hT => by
    have hTeq : T = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa using hT
    subst hTeq
    have hall : (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
        reservoirSetAdd K mMax ω 0 hd = Finset.univ) = Finset.univ := by
      ext ω
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, iff_true, reservoirSetAdd, reservoirEmbAdd]
      ext x
      simp
    rw [hall, Finset.card_univ, Nat.add_zero, Nat.choose_self, mul_one]
  | d + 1, hd, T, hT => by
    classical
    set idx : Fin mMax := ⟨K + d, hd⟩
    -- Split `ReservoirSeed mMax` into coordinate `idx` and the remaining coordinates.
    let Rest := (t : {t : Fin mMax // t ≠ idx}) → Fin (t.1.val + 1)
    let split : ReservoirSeed mMax ≃ Fin (K + d + 1) × Rest :=
      { toFun := fun ω ↦ (ω idx, fun t ↦ ω t.1)
        invFun := fun p t ↦ if h : t = idx then h ▸ p.1 else p.2 ⟨t, h⟩
        left_inv := fun ω ↦ by
          funext t
          by_cases h : t = idx
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨r, g⟩ ↦ by
          refine Prod.ext (by simp) (funext fun ⟨t, ht⟩ ↦ by simp [ht]) }
    have hih_prev := card_filter_reservoirSetAdd_eq (K := K) (mMax := mMax) d (Nat.le_of_succ_le hd)
    -- For any `g : Rest`, the prefix embedding at step `d` does not depend on `r`.
    let embOfRest (g : Rest) : Fin K ↪ Fin (K + d) :=
      reservoirEmbAdd K mMax (split.symm (⟨0, Nat.succ_pos _⟩, g)) d (Nat.le_of_succ_le hd)
    have hemb_eq : ∀ (r : Fin (K + d + 1)) (g : Rest),
        reservoirEmbAdd K mMax (split.symm (r, g)) d (Nat.le_of_succ_le hd) = embOfRest g := by
      intro r g
      refine reservoirEmbAdd_congr d (Nat.le_of_succ_le hd) fun t ht ↦ ?_
      have hne : t ≠ idx := fun h ↦ by subst h; simp [idx] at ht
      simp [split, hne]
    have hcard_rest_eq : ∀ S : Finset (Fin (K + d)), S.card = K →
        (K + d + 1) * (Finset.univ.filter fun g : Rest ↦ Finset.univ.image (embOfRest g) = S).card =
        (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
          reservoirSetAdd K mMax ω d (Nat.le_of_succ_le hd) = S).card := by
      intro S _
      have hbij : (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
          reservoirSetAdd K mMax ω d (Nat.le_of_succ_le hd) = S).card =
          ((Finset.univ : Finset (Fin (K + d + 1))) ×ˢ
            (Finset.univ.filter fun g : Rest ↦ Finset.univ.image (embOfRest g) = S)).card := by
        refine Finset.card_bij (fun ω _ ↦ split ω) ?_ ?_ ?_
        · intro ω hω
          rw [Finset.mem_filter] at hω
          have hω' := hω.2
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
          have heq := hemb_eq (split ω).1 (split ω).2
          rw [split.symm_apply_apply] at heq
          rw [← hω', reservoirSetAdd, heq]
        · intro ω₁ _ ω₂ _ h; exact split.injective h
        · rintro ⟨r, g⟩ hp
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp
          refine ⟨split.symm (r, g), ?_, split.apply_symm_apply (r, g)⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [reservoirSetAdd, hemb_eq]; exact hp⟩
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hbinom : (K + d + 1) * (K + d).choose K = (d + 1) * (K + d + 1).choose K := by
      have h1 := Nat.choose_symm (Nat.le_add_right K d)
      have h2 := Nat.choose_symm (Nat.le_add_right K (d + 1))
      have hs1 : K + d - K = d := by omega
      have hs2 : K + (d + 1) - K = d + 1 := by omega
      rw [hs1] at h1
      rw [hs2] at h2
      have hpas := Nat.choose_succ_succ (K + d) d
      have hrec := Nat.choose_succ_right_eq (K + d) d
      have hs3 : K + d - d = K := by omega
      rw [hs3] at hrec
      rw [← h1, show K + d + 1 = K + (d + 1) by omega, ← h2]
      have hmul : (K + (d + 1)).choose (d + 1) * (d + 1) =
          (K + d).choose d * (d + 1) + (K + d).choose (d + 1) * (d + 1) := by
        rw [show K + (d + 1) = (K + d) + 1 by omega, hpas, add_mul]
      linarith
    have hStep : (K + d + 1) *
        (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
          reservoirSetAdd K mMax ω (d + 1) hd = T).card * (K + d).choose K =
        (d + 1) * Fintype.card (ReservoirSeed mMax) := by
      let T' : Finset (Fin (K + d)) := Finset.univ.filter fun x ↦ x.castSucc ∈ T
      by_cases hlast : Fin.last (K + d) ∈ T
      · -- Case `Fin.last (K + d) ∈ T`: `T'.card = K - 1`, `K ≥ 1`.
        have hT'_card : T'.card + 1 = K := by
          have hbij : (T.erase (Fin.last (K + d))).card = T'.card := by
            refine Finset.card_bij (fun y hy ↦ ⟨y.val, ?_⟩) ?_ ?_ ?_
            · have hne : y ≠ Fin.last (K + d) := (Finset.mem_erase.mp hy).1
              have hlt := y.isLt
              have hval : y.val ≠ K + d := fun hv ↦ hne (Fin.ext hv)
              omega
            · intro y hy
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and]
              have hcast : (⟨y.val, by
                have hne : y ≠ Fin.last (K + d) := (Finset.mem_erase.mp hy).1
                have hlt := y.isLt
                have hval : y.val ≠ K + d := fun hv ↦ hne (Fin.ext hv)
                omega⟩ : Fin (K + d)).castSucc = y := Fin.ext rfl
              rw [hcast]
              exact (Finset.mem_erase.mp hy).2
            · intro y₁ _ y₂ _ h
              exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro x hx
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and] at hx
              refine ⟨x.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last x, hx⟩, Fin.ext rfl⟩
          have herase := Finset.card_erase_add_one hlast
          omega
        have hcard_eq : (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
            reservoirSetAdd K mMax ω (d + 1) hd = T).card =
            ∑ x ∈ Finset.univ \ T',
              (Finset.univ.filter fun g : Rest ↦
                Finset.univ.image (embOfRest g) = insert x T').card := by
          rw [← Finset.card_biUnion]
          · refine Finset.card_bij
              (fun ω _ ↦ (split ω).2) ?_ ?_ ?_
            · intro ω hω
              rw [Finset.mem_filter] at hω
              have hω' := hω.2
              simp only [reservoirSetAdd, reservoirEmbAdd] at hω'
              have heq := hemb_eq (split ω).1 (split ω).2
              rw [split.symm_apply_apply] at heq
              rw [heq] at hω'
              obtain ⟨hr, hnot, himg⟩ := (image_stepEmb_eq_of_mem _ _ hlast).mp hω'
              refine Finset.mem_biUnion.mpr ⟨embOfRest (split ω).2 ⟨(ω idx).val, hr⟩, ?_, ?_⟩
              · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
                exact hnot
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact himg
            · intro ω₁ hω₁ ω₂ hω₂ hrest
              rw [Finset.mem_filter] at hω₁ hω₂
              have h1 := hω₁.2
              have h2 := hω₂.2
              simp only [reservoirSetAdd, reservoirEmbAdd] at h1 h2
              have heq1 := hemb_eq (split ω₁).1 (split ω₁).2
              have heq2 := hemb_eq (split ω₂).1 (split ω₂).2
              rw [split.symm_apply_apply] at heq1 heq2
              rw [heq1] at h1; rw [heq2, ← hrest] at h2
              obtain ⟨hr₁, hnot₁, himg₁⟩ := (image_stepEmb_eq_of_mem _ _ hlast).mp h1
              obtain ⟨hr₂, hnot₂, himg₂⟩ := (image_stepEmb_eq_of_mem _ _ hlast).mp h2
              have hxeq : embOfRest (split ω₁).2 ⟨(ω₁ idx).val, hr₁⟩ =
                  embOfRest (split ω₁).2 ⟨(ω₂ idx).val, hr₂⟩ := by
                have hmem : embOfRest (split ω₁).2 ⟨(ω₁ idx).val, hr₁⟩ ∈
                    insert (embOfRest (split ω₁).2 ⟨(ω₂ idx).val, hr₂⟩)
                      (Finset.univ.filter fun x : Fin (K + d) ↦ x.castSucc ∈ T) := by
                  have hset := himg₁.symm.trans himg₂
                  exact hset ▸ Finset.mem_insert_self _ _
                rcases Finset.mem_insert.mp hmem with heq | hmemT'
                · exact heq
                · exact absurd hmemT' hnot₁
              have hval_eq : (ω₁ idx).val = (ω₂ idx).val := by
                have hfin := (embOfRest (split ω₁).2).injective hxeq
                simpa using congrArg Fin.val hfin
              have hr_eq : (split ω₁).1 = (split ω₂).1 := Fin.ext hval_eq
              exact split.injective (Prod.ext hr_eq hrest)
            · intro g hg
              rcases Finset.mem_biUnion.mp hg with ⟨x, hx, hg'⟩
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'
              have hximg : x ∈ Finset.univ.image (embOfRest g) := by
                rw [hg']; exact Finset.mem_insert_self _ _
              rcases Finset.mem_image.mp hximg with ⟨j, -, hjx⟩
              let r : Fin (K + d + 1) := ⟨j.val, by omega⟩
              refine ⟨split.symm (r, g), ?_, by simp [split.apply_symm_apply]⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [reservoirSetAdd, reservoirEmbAdd, hemb_eq]
              have hr_val : (split.symm (r, g) idx) = r := by dsimp only [split]; simp
              rw [hr_val, image_stepEmb_eq_of_mem _ _ hlast]
              refine ⟨j.isLt, ?_, ?_⟩
              · change embOfRest g j ∉ T'; rwa [hjx]
              · change Finset.univ.image (embOfRest g) = insert (embOfRest g j) T'
                rwa [hjx]
          · intro x₁ hx₁ x₂ hx₂ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro g hg₁ hg₂
            simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx₁ hx₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
            have hmem : x₁ ∈ insert x₂ T' := by rw [← hg₂, hg₁]; exact Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp hmem with rfl | hx1T
            · exact hne rfl
            · exact hx₁ hx1T
        rw [hcard_eq, Finset.mul_sum, Finset.sum_mul]
        have hterm : ∀ x ∈ Finset.univ \ T',
            (K + d + 1) *
              (Finset.univ.filter fun g : Rest ↦
                Finset.univ.image (embOfRest g) = insert x T').card *
              (K + d).choose K = Fintype.card (ReservoirSeed mMax) := by
          intro x hx
          have hxnot : x ∉ T' := (Finset.mem_sdiff.mp hx).2
          have hcardIns : (insert x T').card = K := by
            rw [Finset.card_insert_of_notMem hxnot]; exact hT'_card
          rw [hcard_rest_eq (insert x T') hcardIns]
          exact hih_prev (insert x T') hcardIns
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
        have hsdiff : (Finset.univ \ T').card = d + 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
          omega
        rw [hsdiff]
      · -- Case `Fin.last (K + d) ∉ T`: `T'.card = K`.
        have hT'_card : T'.card = K := by
          have hbij : T.card = T'.card := by
            refine Finset.card_bij (fun y hy ↦ ⟨y.val, ?_⟩) ?_ ?_ ?_
            · have hne : y ≠ Fin.last (K + d) := fun h ↦ hlast (h ▸ hy)
              have hlt := y.isLt
              have hval : y.val ≠ K + d := fun hv ↦ hne (Fin.ext hv)
              omega
            · intro y hy
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and]
              have hcast : (⟨y.val, by
                have hne : y ≠ Fin.last (K + d) := fun h ↦ hlast (h ▸ hy)
                have hlt := y.isLt
                have hval : y.val ≠ K + d := fun hv ↦ hne (Fin.ext hv)
                omega⟩ : Fin (K + d)).castSucc = y := Fin.ext rfl
              rw [hcast]
              exact hy
            · intro y₁ _ y₂ _ h
              exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro x hx
              simp only [T', Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact ⟨x.castSucc, hx, Fin.ext rfl⟩
          omega
        have hcard_eq : (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
            reservoirSetAdd K mMax ω (d + 1) hd = T).card =
            (d + 1) * (Finset.univ.filter fun g : Rest ↦
              Finset.univ.image (embOfRest g) = T').card := by
          have hRcard : (Finset.univ.filter fun r : Fin (K + d + 1) ↦ K ≤ r.val).card = d + 1 := by
            have hbij : (Finset.univ.filter fun r : Fin (K + d + 1) ↦ K ≤ r.val).card =
                (Finset.range (d + 1)).card := by
              refine Finset.card_bij (fun r _ ↦ r.val - K) ?_ ?_ ?_
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                simp only [Finset.mem_range]; omega
              · intro r₁ hr₁ r₂ hr₂ h
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
                exact Fin.ext (by omega)
              · intro t ht
                simp only [Finset.mem_range] at ht
                refine ⟨⟨K + t, by omega⟩, by simp, ?_⟩
                dsimp only
                omega
            rw [hbij, Finset.card_range]
          trans ((Finset.univ.filter fun r : Fin (K + d + 1) ↦ K ≤ r.val) ×ˢ
              (Finset.univ.filter fun g : Rest ↦ Finset.univ.image (embOfRest g) = T')).card
          · refine Finset.card_bij (fun ω _ ↦ split ω) ?_ ?_ ?_
            · intro ω hω
              rw [Finset.mem_filter] at hω
              have hω' := hω.2
              simp only [reservoirSetAdd, reservoirEmbAdd] at hω'
              have heq := hemb_eq (split ω).1 (split ω).2
              rw [split.symm_apply_apply] at heq
              rw [heq] at hω'
              obtain ⟨himg, hK⟩ := (image_stepEmb_eq_of_notMem _ _ hlast).mp hω'
              refine Finset.mem_product.mpr ⟨?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hK
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact himg
            · intro ω₁ _ ω₂ _ h; exact split.injective h
            · rintro ⟨r, g⟩ hp
              rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
              refine ⟨split.symm (r, g), ?_, split.apply_symm_apply (r, g)⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [reservoirSetAdd, reservoirEmbAdd, hemb_eq]
              have hr_val : (split.symm (r, g) idx) = r := by dsimp only [split]; simp
              rw [hr_val, image_stepEmb_eq_of_notMem _ _ hlast]
              exact ⟨hp2, hp1⟩
          · rw [Finset.card_product, hRcard]
        rw [hcard_eq]
        calc (K + d + 1) * ((d + 1) *
              (Finset.univ.filter fun g : Rest ↦ Finset.univ.image (embOfRest g) = T').card) *
              (K + d).choose K
            = (d + 1) * ((K + d + 1) *
                (Finset.univ.filter fun g : Rest ↦ Finset.univ.image (embOfRest g) = T').card *
                (K + d).choose K) := by ring
          _ = (d + 1) * ((Finset.univ.filter fun ω : ReservoirSeed mMax ↦
                reservoirSetAdd K mMax ω d (Nat.le_of_succ_le hd) = T').card *
                (K + d).choose K) := by rw [hcard_rest_eq T' hT'_card]
          _ = (d + 1) * Fintype.card (ReservoirSeed mMax) := by rw [hih_prev T' hT'_card]
    have hmul : (d + 1) *
        ((Finset.univ.filter fun ω : ReservoirSeed mMax ↦
          reservoirSetAdd K mMax ω (d + 1) hd = T).card * (K + d + 1).choose K) =
        (d + 1) * Fintype.card (ReservoirSeed mMax) := by
      calc (d + 1) * ((Finset.univ.filter fun ω : ReservoirSeed mMax ↦
              reservoirSetAdd K mMax ω (d + 1) hd = T).card * (K + d + 1).choose K)
          = (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
              reservoirSetAdd K mMax ω (d + 1) hd = T).card *
              ((d + 1) * (K + d + 1).choose K) := by ring
        _ = (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
              reservoirSetAdd K mMax ω (d + 1) hd = T).card *
              ((K + d + 1) * (K + d).choose K) := by rw [← hbinom]
        _ = (K + d + 1) * (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
              reservoirSetAdd K mMax ω (d + 1) hd = T).card * (K + d).choose K := by ring
        _ = (d + 1) * Fintype.card (ReservoirSeed mMax) := hStep
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) hmul

/-- Elementary binomial ratio bound: `C(m - t, K) / C(m, K) ≤ (1 - t / m) ^ K` for `K ≤ m`
and `t ≤ m` (`arXiv:2604.20394`, Proof of `lem:heavy-hit`, L1233–1237). -/
theorem choose_sub_div_choose_le_pow {m t : ℕ} (ht : t ≤ m) :
    ∀ K : ℕ, K ≤ m →
      ((m - t).choose K : ℝ) / (m.choose K : ℝ) ≤ (1 - (t : ℝ) / (m : ℝ)) ^ K
  | 0, _ => by simp
  | K + 1, hKm => by
    have hmpos : 0 < m := by omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have h1sub : 0 ≤ 1 - (t : ℝ) / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hmR]
      exact_mod_cast ht
    by_cases hmt : m - t < K + 1
    · rw [Nat.choose_eq_zero_of_lt hmt, Nat.cast_zero, zero_div]
      exact pow_nonneg h1sub (K + 1)
    · have hmt_ge : K + 1 ≤ m - t := Nat.le_of_not_lt hmt
      have hch_pos : (0 : ℝ) < (m.choose (K + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos hKm
      have hchK_pos : (0 : ℝ) < (m.choose K : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_of_succ_le hKm)
      have hrec1 : ((m - t).choose (K + 1) : ℝ) * ((K + 1 : ℕ) : ℝ) =
          ((m - t).choose K : ℝ) * ((m - t - K : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq (m - t) K
      have hrec2 : (m.choose (K + 1) : ℝ) * ((K + 1 : ℕ) : ℝ) =
          (m.choose K : ℝ) * ((m - K : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq m K
      have hmK_pos : (0 : ℝ) < ((m - K : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < m - K)
      have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      have hfactor : ((m - t - K : ℕ) : ℝ) / ((m - K : ℕ) : ℝ) ≤ 1 - (t : ℝ) / (m : ℝ) := by
        have hsub1 : ((m - t - K : ℕ) : ℝ) = (m : ℝ) - (K : ℝ) - (t : ℝ) := by
          have : m - t - K + t + K = m := by omega
          have hR : ((m - t - K : ℕ) : ℝ) + (t : ℝ) + (K : ℝ) = (m : ℝ) := by exact_mod_cast this
          linarith
        have hsub2 : ((m - K : ℕ) : ℝ) = (m : ℝ) - (K : ℝ) := by
          exact_mod_cast Nat.cast_sub (by omega : K ≤ m)
        rw [hsub1, hsub2, sub_div, div_self (by linarith : (m : ℝ) - (K : ℝ) ≠ 0)]
        have hle : (t : ℝ) / (m : ℝ) ≤ (t : ℝ) / ((m : ℝ) - (K : ℝ)) := by
          refine div_le_div_of_nonneg_left (Nat.cast_nonneg t) (by linarith) (by linarith)
        linarith
      have hratio : ((m - t).choose (K + 1) : ℝ) / (m.choose (K + 1) : ℝ) =
          (((m - t).choose K : ℝ) / (m.choose K : ℝ)) *
            (((m - t - K : ℕ) : ℝ) / ((m - K : ℕ) : ℝ)) := by
        field_simp [hch_pos.ne', hchK_pos.ne', hmK_pos.ne']
        nlinarith [hrec1, hrec2]
      rw [hratio, pow_succ]
      exact mul_le_mul (choose_sub_div_choose_le_pow ht K (Nat.le_of_succ_le hKm))
        hfactor (div_nonneg (Nat.cast_nonneg _) hmK_pos.le) (pow_nonneg h1sub K)

/-- Miss probability for a fixed subset `A ⊆ Fin (K + d)` of size `t`:
`Pr[reservoir misses A] ≤ (1 - t / m) ^ K`. -/
theorem reservoir_miss_prob_le {K mMax d : ℕ} (hd : K + d ≤ mMax)
    (A : Finset (Fin (K + d))) :
    (Finset.dens (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
      Disjoint (reservoirSetAdd K mMax ω d hd) A) : ℝ) ≤
      (1 - (A.card : ℝ) / ((K + d : ℕ) : ℝ)) ^ K := by
  classical
  have hdisj : (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
      Disjoint (reservoirSetAdd K mMax ω d hd) A) =
      ((Finset.univ \ A).powersetCard K).biUnion fun T ↦
        Finset.univ.filter fun ω : ReservoirSeed mMax ↦ reservoirSetAdd K mMax ω d hd = T := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard]
    constructor
    · intro h
      refine ⟨reservoirSetAdd K mMax ω d hd, ⟨?_, card_reservoirSetAdd K mMax ω d hd⟩, rfl⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp h hx⟩
    · rintro ⟨T, ⟨hTsub, _⟩, rfl⟩
      exact Finset.disjoint_left.mpr fun x hx ↦ (Finset.mem_sdiff.mp (hTsub hx)).2
  have hcard_mul : (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
      Disjoint (reservoirSetAdd K mMax ω d hd) A).card * (K + d).choose K =
      (K + d - A.card).choose K * Fintype.card (ReservoirSeed mMax) := by
    rw [hdisj, Finset.card_biUnion]
    · rw [Finset.sum_mul]
      have hterm : ∀ T ∈ (Finset.univ \ A).powersetCard K,
          (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
            reservoirSetAdd K mMax ω d hd = T).card * (K + d).choose K =
            Fintype.card (ReservoirSeed mMax) := by
        intro T hT
        exact card_filter_reservoirSetAdd_eq d hd T (Finset.mem_powersetCard.mp hT).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    · intro T₁ _ T₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ω h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have hch_pos : (0 : ℝ) < ((K + d).choose K : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right K d)
  have hΩ_pos : (0 : ℝ) < (Fintype.card (ReservoirSeed mMax) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ReservoirSeed mMax)
  have hdens_eq :
      (Finset.dens (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
        Disjoint (reservoirSetAdd K mMax ω d hd) A) : ℝ) =
      ((K + d - A.card).choose K : ℝ) / ((K + d).choose K : ℝ) := by
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
    have hR : ((Finset.univ.filter fun ω : ReservoirSeed mMax ↦
        Disjoint (reservoirSetAdd K mMax ω d hd) A).card : ℝ) * ((K + d).choose K : ℝ) =
        ((K + d - A.card).choose K : ℝ) * (Fintype.card (ReservoirSeed mMax) : ℝ) := by
      exact_mod_cast hcard_mul
    field_simp [hch_pos.ne', hΩ_pos.ne']
    linarith
  rw [hdens_eq]
  have hAle : A.card ≤ K + d := by
    simpa [Fintype.card_fin] using Finset.card_le_univ A
  exact choose_sub_div_choose_le_pow hAle K (Nat.le_add_right K d)

/-! ### Lemma `lem:heavy-hit` (Hitting All Heavy Intervals) -/

/-- Event of Lemma `lem:heavy-hit`: every interval `(a, b] ⊆ [N]` containing strictly more than
`τ * m` stream items contains at least one item stored in the final reservoir `buf`. -/
def HeavyHitEvent {N M K : ℕ} (τ : ℝ) (s : List (Fin N × Fin (M + 1)))
    (buf : Fin K → Option (Fin N × Fin (M + 1))) : Prop :=
  ∀ a b : ℕ, a < b → b ≤ N →
    τ * (s.length : ℝ) < (rangeCount (liftNatStream s) a b : ℝ) →
    ∃ slot : Fin K, ∃ p : Fin N × Fin (M + 1),
      buf slot = some p ∧ a ≤ p.1.val ∧ p.1.val < b

/-- Helper: `rangeCount (liftNatStream s) a b` equals the number of indices `i : Fin s.length`
with `a ≤ (s.get i).1.val < b`. -/
private theorem rangeCount_eq_card_fin {N M : ℕ} (s : List (Fin N × Fin (M + 1))) (a b : ℕ) :
    rangeCount (liftNatStream s) a b =
      (Finset.univ.filter fun i : Fin s.length ↦
        a ≤ (s.get i).1.val ∧ (s.get i).1.val < b).card := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    rw [liftNatStream_cons, rangeCount_cons, ih]
    have hsplit : (Finset.univ.filter fun i : Fin (p :: ps).length ↦
        a ≤ ((p :: ps).get i).1.val ∧ ((p :: ps).get i).1.val < b).card =
        (if a ≤ p.1.val ∧ p.1.val < b then 1 else 0) +
        (Finset.univ.filter fun i : Fin ps.length ↦
          a ≤ (ps.get i).1.val ∧ (ps.get i).1.val < b).card := by
      classical
      have hcard := Fin.card_filter_univ_succ
        (p := fun i : Fin (ps.length + 1) ↦
          a ≤ ((p :: ps).get i).1.val ∧ ((p :: ps).get i).1.val < b)
      simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ] at hcard ⊢
      by_cases h : a ≤ p.1.val ∧ p.1.val < b
      · rw [ite_eq_left h] at hcard ⊢; omega
      · rw [ite_eq_right h] at hcard ⊢; omega
    exact hsplit.symm

/-- **Lemma `lem:heavy-hit` (general exponential tail, `arXiv:2604.20394`, Section 2.1 /
Appendix A)**: for any `τ > 0` and any stream `s` of length `≤ mMax`, the reservoir fails to hit
some heavy interval `(a, b] ⊆ [N]` with probability at most `N² * exp(-K * τ)`. -/
theorem reservoir_heavyHit_errorProb_le {N M K mMax : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (s : List (Fin N × Fin (M + 1))) (hs : s.length ≤ mMax) :
    (reservoirRandom (Fin N × Fin (M + 1)) K mMax).errorProb (HeavyHitEvent τ) s ≤
      (N : ℝ) ^ 2 * Real.exp (-(K : ℝ) * τ) := by
  classical
  rw [reservoirRandom, Randomized.errorProb_map_uniformOfFintype]
  by_cases hmK : s.length ≤ K
  · -- Deterministic case `m ≤ K`: every stream item is stored in the reservoir.
    have hemp : (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
        ¬HeavyHitEvent τ s ((reservoirAlg K mMax ω).run s)) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun ω hω ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      apply hω
      intro a b hab hb hheavy
      have hpos : 0 < rangeCount (liftNatStream s) a b := by
        by_contra h0
        have heq0 : rangeCount (liftNatStream s) a b = 0 := Nat.eq_zero_of_not_pos h0
        rw [heq0, Nat.cast_zero] at hheavy
        have hnn : 0 ≤ τ * (s.length : ℝ) := by positivity
        linarith
      rw [rangeCount_eq_card_fin] at hpos
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hmK⟩, s.get i, ?_, hi.1, hi.2⟩
      rw [Algorithm.run, state_reservoirAlg K mMax ω s hs]
      simp only [reservoirAlg, reservoirIdx_of_le ω s.length hmK hs i, Option.map_some]
    rw [hemp, Finset.dens_empty, NNRat.cast_zero]
    positivity
  · -- Random case `K < m`: union bound over all `≤ N²` intervals `(a, b] ⊆ [N]`.
    have hKm : K ≤ s.length := Nat.le_of_not_le hmK
    set d : ℕ := s.length - K
    have hKd : K + d = s.length := Nat.add_sub_of_le hKm
    have hd : K + d ≤ mMax := hKd.symm ▸ hs
    let intervals : Finset (Fin N × Fin N) :=
      Finset.univ.filter fun q ↦ q.1.val ≤ q.2.val ∧
        τ * (s.length : ℝ) < (rangeCount (liftNatStream s) q.1.val (q.2.val + 1) : ℝ)
    let heavyIdx (q : Fin N × Fin N) : Finset (Fin (K + d)) :=
      Finset.univ.filter fun i ↦
        q.1.val ≤ (s.get (i.cast hKd)).1.val ∧ (s.get (i.cast hKd)).1.val < q.2.val + 1
    let badInt (q : Fin N × Fin N) : Finset (ReservoirSeed mMax) :=
      Finset.univ.filter fun ω ↦ Disjoint (reservoirSetAdd K mMax ω d hd) (heavyIdx q)
    have hsub : (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
        ¬HeavyHitEvent τ s ((reservoirAlg K mMax ω).run s)) ⊆ intervals.biUnion badInt := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      by_contra hnot
      apply hω
      intro a b hab hb hheavy
      have haN : a < N := lt_of_lt_of_le hab hb
      have hb1 : b - 1 < N := by omega
      let q : Fin N × Fin N := (⟨a, haN⟩, ⟨b - 1, hb1⟩)
      have hq_mem : q ∈ intervals := by
        simp only [intervals, Finset.mem_filter, Finset.mem_univ, true_and, q]
        refine ⟨by omega, ?_⟩
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      have hnotq : ω ∉ badInt q := fun hm ↦ hnot (Finset.mem_biUnion.mpr ⟨q, hq_mem, hm⟩)
      simp only [badInt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff]
        at hnotq
      rcases hnotq with ⟨i, hi_res, hi_int⟩
      rcases Finset.mem_image.mp hi_res with ⟨slot, -, rfl⟩
      simp only [heavyIdx, Finset.mem_filter, Finset.mem_univ, true_and, q,
        Nat.sub_add_cancel (by omega : 1 ≤ b)] at hi_int
      refine ⟨slot, s.get ((reservoirEmbAdd K mMax ω d hd slot).cast hKd), ?_, hi_int.1, hi_int.2⟩
      rw [Algorithm.run, state_reservoirAlg K mMax ω s hs]
      simp only [reservoirAlg]
      have hidx : reservoirIdx K mMax ω s.length hs slot =
          some ((reservoirEmbAdd K mMax ω d hd slot).cast hKd) := by
        rw [← reservoirIdx_cast_len ω hKd hd hs slot, reservoirIdx_eq_some_embAdd ω d hd slot]
        rfl
      rw [hidx, Option.map_some]
    have hcard_int : (intervals.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hle : intervals.card ≤ Fintype.card (Fin N × Fin N) := Finset.card_le_univ _
      rw [Fintype.card_prod, Fintype.card_fin, ← sq] at hle
      exact_mod_cast hle
    calc (Finset.dens (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
            ¬HeavyHitEvent τ s ((reservoirAlg K mMax ω).run s)) : ℝ)
        ≤ (Finset.dens (intervals.biUnion badInt) : ℝ) := by exact_mod_cast Finset.dens_mono hsub
      _ ≤ ∑ q ∈ intervals, (Finset.dens (badInt q) : ℝ) := dens_biUnion_le intervals badInt
      _ ≤ ∑ _q ∈ intervals, Real.exp (-(K : ℝ) * τ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hq' := (Finset.mem_filter.mp hq).2.2
          have hcard_eq :
              (heavyIdx q).card = rangeCount (liftNatStream s) q.1.val (q.2.val + 1) := by
            rw [rangeCount_eq_card_fin]
            refine Finset.card_bij (fun i _ ↦ i.cast hKd) ?_ ?_ ?_
            · intro i hi; simp only [heavyIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact hi
            · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              refine ⟨i.cast hKd.symm, ?_, by simp⟩
              simp only [heavyIdx, Finset.mem_filter, Finset.mem_univ, true_and]
              have hcast : (i.cast hKd.symm).cast hKd = i := Fin.ext rfl
              rw [hcast]
              exact hi
          have hmiss := reservoir_miss_prob_le hd (heavyIdx q)
          have hmpos : (0 : ℝ) < (s.length : ℝ) := by
            have : 0 < (heavyIdx q).card := by
              rw [hcard_eq]
              by_contra h0
              have heq0 : rangeCount (liftNatStream s) q.1.val (q.2.val + 1) = 0 :=
                Nat.eq_zero_of_not_pos h0
              rw [heq0, Nat.cast_zero] at hq'
              have hnn : 0 ≤ τ * (s.length : ℝ) := by positivity
              linarith
            have : 0 < s.length := by
              have hle : (heavyIdx q).card ≤ K + d := by
                simpa [Fintype.card_fin] using Finset.card_le_univ (heavyIdx q)
              omega
            exact_mod_cast this
          have hbase_nn : 0 ≤ 1 - ((heavyIdx q).card : ℝ) / ((K + d : ℕ) : ℝ) := by
            have hle : (heavyIdx q).card ≤ K + d := by
              simpa [Fintype.card_fin] using Finset.card_le_univ (heavyIdx q)
            rw [sub_nonneg, div_le_one (by rw [hKd]; exact hmpos)]
            exact_mod_cast hle
          have hbase_le : 1 - ((heavyIdx q).card : ℝ) / ((K + d : ℕ) : ℝ) ≤ Real.exp (-τ) := by
            have hlt : τ < ((heavyIdx q).card : ℝ) / ((K + d : ℕ) : ℝ) := by
              rw [hcard_eq, hKd, lt_div_iff₀ hmpos]
              exact hq'
            have h1 : 1 - ((heavyIdx q).card : ℝ) / ((K + d : ℕ) : ℝ) ≤ -τ + 1 := by linarith
            exact h1.trans (Real.add_one_le_exp (-τ))
          calc (Finset.dens (badInt q) : ℝ)
              ≤ (1 - ((heavyIdx q).card : ℝ) / ((K + d : ℕ) : ℝ)) ^ K := hmiss
            _ ≤ (Real.exp (-τ)) ^ K := pow_le_pow_left₀ hbase_nn hbase_le K
            _ = Real.exp (-(K : ℝ) * τ) := by
                rw [← Real.exp_nat_mul]
                congr 1; ring
      _ = (intervals.card : ℝ) * Real.exp (-(K : ℝ) * τ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 * Real.exp (-(K : ℝ) * τ) :=
          mul_le_mul_of_nonneg_right hcard_int (Real.exp_pos _).le

/-- **Lemma `lem:heavy-hit` (`1 / N²` specialization, `arXiv:2604.20394`, Section 2.1)**:
for `N ≥ 2` and `K ≥ 4 * log N / τ`, the heavy-interval failure probability is at most `1 / N²`. -/
theorem reservoir_heavyHit_errorProb_le_inv_sq {N M K mMax : ℕ} {τ : ℝ} (hN : 2 ≤ N)
    (hτ : 0 < τ) (hK : 4 * Real.log (N : ℝ) / τ ≤ (K : ℝ))
    (s : List (Fin N × Fin (M + 1))) (hs : s.length ≤ mMax) :
    (reservoirRandom (Fin N × Fin (M + 1)) K mMax).errorProb (HeavyHitEvent τ) s ≤
      1 / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hKτ : 4 * Real.log (N : ℝ) ≤ (K : ℝ) * τ := (div_le_iff₀ hτ).mp hK
  have hexp : Real.exp (-(K : ℝ) * τ) ≤ 1 / (N : ℝ) ^ 4 := by
    calc Real.exp (-(K : ℝ) * τ)
        ≤ Real.exp (-(4 * Real.log (N : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (4 * Real.log (N : ℝ)))⁻¹ := Real.exp_neg _
      _ = ((Real.exp (Real.log (N : ℝ))) ^ 4)⁻¹ := by
          rw [show (4 : ℝ) * Real.log (N : ℝ) = ((4 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num,
            Real.exp_nat_mul]
      _ = 1 / (N : ℝ) ^ 4 := by rw [Real.exp_log hNpos, one_div]
  calc (reservoirRandom (Fin N × Fin (M + 1)) K mMax).errorProb (HeavyHitEvent τ) s
      ≤ (N : ℝ) ^ 2 * Real.exp (-(K : ℝ) * τ) := reservoir_heavyHit_errorProb_le hτ s hs
    _ ≤ (N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 1 / (N : ℝ) ^ 2 := by
        field_simp [hNpos.ne']

/-! ### Candidate Splits and Lemma `lem:candidate-quality` -/

/-- Candidate split set `S = {0, N} ∪ {x, x - 1 : (x, y) ∈ reservoir, x > 1}`
(Section 2.1, Algorithm Step 1, L379). In 0-indexed `x : Fin N`, `x_1based > 1` is `0 < x.val`,
`x_1based - 1` is `x.castSucc`, and `x_1based` is `x.succ`. -/
def candidateSplits {N M K : ℕ} (buf : Fin K → Option (Fin N × Fin (M + 1))) :
    Finset (Fin (N + 1)) :=
  insert (0 : Fin (N + 1)) <|
  insert (Fin.last N) <|
    Finset.univ.biUnion fun slot : Fin K ↦
      match buf slot with
      | none => ∅
      | some p => if 0 < p.1.val then {p.1.castSucc, p.1.succ} else ∅

theorem zero_mem_candidateSplits {N M K : ℕ} (buf : Fin K → Option (Fin N × Fin (M + 1))) :
    (0 : Fin (N + 1)) ∈ candidateSplits buf :=
  Finset.mem_insert_self _ _

theorem last_mem_candidateSplits {N M K : ℕ} (buf : Fin K → Option (Fin N × Fin (M + 1))) :
    Fin.last N ∈ candidateSplits buf :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem candidateSplits_nonempty {N M K : ℕ} (buf : Fin K → Option (Fin N × Fin (M + 1))) :
    (candidateSplits buf).Nonempty :=
  ⟨0, zero_mem_candidateSplits buf⟩

/-- **Lemma `lem:candidate-quality` (deterministic step, `arXiv:2604.20394`, Section 2.1)**:
Conditioned on `HeavyHitEvent τ s buf`, if `τ * M² ≤ ε / 16` then there exists a candidate split
`j ∈ candidateSplits buf` satisfying `L(j) ≤ OPT + ε / 16`. -/
theorem exists_candidate_loss_le_of_heavyHit {N M K : ℕ} {τ ε : ℝ} (hε : 0 ≤ ε)
    (hτM : τ * (M : ℝ) ^ 2 ≤ ε / 16)
    (s : List (Fin N × Fin (M + 1))) (buf : Fin K → Option (Fin N × Fin (M + 1)))
    (hhit : HeavyHitEvent τ s buf) :
    ∃ j ∈ candidateSplits buf,
      regressionLoss (liftNatStream s) j ≤ regressionOpt (liftNatStream s) + ε / 16 := by
  classical
  set S := candidateSplits buf
  obtain ⟨jStar, hjStar⟩ := exists_regressionOpt_split (liftNatStream s)
  by_cases hmem : jStar ∈ S
  · refine ⟨jStar, hmem, ?_⟩
    rw [hjStar]
    linarith
  · -- `0 ∈ S` and `Fin.last N ∈ S`, so `0 < jStar.val < N`.
    have hjStar_pos : 0 < jStar.val := by
      by_contra h0
      have hzeq : jStar = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact hmem (hzeq ▸ zero_mem_candidateSplits buf)
    let above : Finset (Fin (N + 1)) := S.filter fun t ↦ jStar.val < t.val
    have habove : above.Nonempty := by
      refine ⟨Fin.last N, Finset.mem_filter.mpr ⟨last_mem_candidateSplits buf, ?_⟩⟩
      have hne : jStar ≠ Fin.last N := fun h ↦ hmem (h ▸ last_mem_candidateSplits buf)
      have hlt := jStar.isLt
      have hval : jStar.val ≠ N := fun hv ↦ hne (Fin.ext hv)
      simp only [Fin.val_last]; omega
    let j : Fin (N + 1) := above.min' habove
    have hj_mem : j ∈ above := Finset.min'_mem above habove
    have hjS : j ∈ S := (Finset.mem_filter.mp hj_mem).1
    have hj_gt : jStar.val < j.val := (Finset.mem_filter.mp hj_mem).2
    have hj_min : ∀ t ∈ S, jStar.val < t.val → j.val ≤ t.val := by
      intro t ht hgt
      have ht_ab : t ∈ above := Finset.mem_filter.mpr ⟨ht, hgt⟩
      exact Finset.min'_le above t ht_ab
    -- No sampled point has feature value in `(jStar, j]`.
    have hno_sample : ¬∃ slot : Fin K, ∃ p : Fin N × Fin (M + 1),
        buf slot = some p ∧ jStar.val ≤ p.1.val ∧ p.1.val < j.val := by
      rintro ⟨slot, p, hbuf, hlo, hhi⟩
      have hp_pos : 0 < p.1.val := lt_of_lt_of_le hjStar_pos hlo
      have hcast_mem : p.1.castSucc ∈ S := by
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_biUnion.mpr ⟨slot, Finset.mem_univ slot, ?_⟩
        simp [hbuf, hp_pos]
      have hsucc_mem : p.1.succ ∈ S := by
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_biUnion.mpr ⟨slot, Finset.mem_univ slot, ?_⟩
        simp [hbuf, hp_pos]
      by_cases hlt : p.1.val + 1 < j.val
      · have hle := hj_min p.1.succ hsucc_mem (by simp only [Fin.val_succ]; omega)
        simp only [Fin.val_succ] at hle
        omega
      · have heq : p.1.val + 1 = j.val := by omega
        by_cases hjeq : jStar.val = p.1.val
        · have hfeq : jStar = p.1.castSucc := Fin.ext hjeq
          exact hmem (hfeq ▸ hcast_mem)
        · have hle := hj_min p.1.castSucc hcast_mem (by simp only [Fin.val_castSucc]; omega)
          simp only [Fin.val_castSucc] at hle
          omega
    -- By `HeavyHitEvent`, the interval `(jStar, j]` contains at most `τ * m` stream items.
    have hcnt_le : (rangeCount (liftNatStream s) jStar.val j.val : ℝ) ≤ τ * (s.length : ℝ) := by
      by_contra hgt
      push Not at hgt
      have hjN : j.val ≤ N := Nat.le_of_lt_succ j.isLt
      exact hno_sample (hhit jStar.val j.val hj_gt hjN hgt)
    -- Apply Lemma `lem:split-shift`.
    refine ⟨j, hjS, ?_⟩
    have hshift := abs_regressionLoss_sub_le (M := (M : ℝ)) (Nat.cast_nonneg M)
      (liftNatStream s) (liftNatStream_mem_Icc s) hj_gt.le
    have hdiff : regressionLoss (liftNatStream s) j - regressionLoss (liftNatStream s) jStar ≤
        (rangeCount (liftNatStream s) jStar.val j.val : ℝ) * (M : ℝ) ^ 2 / (s.length : ℝ) := by
      have := (abs_le.mp hshift).2
      rwa [liftNatStream_length] at this
    rcases Nat.eq_zero_or_pos s.length with h0 | hpos
    · simp only [h0, Nat.cast_zero, div_zero] at hdiff
      linarith [hjStar]
    · have hm : (0 : ℝ) < s.length := by exact_mod_cast hpos
      have hbound : (rangeCount (liftNatStream s) jStar.val j.val : ℝ) * (M : ℝ) ^ 2 /
          (s.length : ℝ) ≤ ε / 16 := by
        calc (rangeCount (liftNatStream s) jStar.val j.val : ℝ) * (M : ℝ) ^ 2 / (s.length : ℝ)
            ≤ (τ * (s.length : ℝ)) * (M : ℝ) ^ 2 / (s.length : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcnt_le (sq_nonneg _)) hm.le
          _ = τ * (M : ℝ) ^ 2 := by field_simp [hm.ne']
          _ ≤ ε / 16 := hτM
      linarith [hjStar]

/-- **Lemma `lem:candidate-quality` (`arXiv:2604.20394`, Section 2.1)**:
with `N ≥ 2`, `τ = ε / (16 M²)`, and `K ≥ 4 * log N / τ`, with probability at least `1 - 1 / N²`
there exists a candidate `j ∈ candidateSplits buf` such that `L(j) ≤ OPT + ε / 16`. -/
theorem reservoir_candidateQuality_errorProb_le {N M K mMax : ℕ} {τ ε : ℝ} (hN : 2 ≤ N)
    (hτ : 0 < τ) (hε : 0 ≤ ε) (hτM : τ * (M : ℝ) ^ 2 ≤ ε / 16)
    (hK : 4 * Real.log (N : ℝ) / τ ≤ (K : ℝ))
    (s : List (Fin N × Fin (M + 1))) (hs : s.length ≤ mMax) :
    (reservoirRandom (Fin N × Fin (M + 1)) K mMax).errorProb
      (fun t buf ↦ ∃ j ∈ candidateSplits buf,
        regressionLoss (liftNatStream t) j ≤ regressionOpt (liftNatStream t) + ε / 16) s ≤
      1 / (N : ℝ) ^ 2 := by
  classical
  have hhit := reservoir_heavyHit_errorProb_le_inv_sq (M := M) (K := K) (mMax := mMax)
    hN hτ hK s hs
  rw [reservoirRandom, Randomized.errorProb_map_uniformOfFintype] at hhit ⊢
  refine le_trans ?_ hhit
  exact_mod_cast Finset.dens_mono fun ω hω ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact fun hh ↦ hω (exists_candidate_loss_le_of_heavyHit hε hτM s _ hh)

/-! ### Reservoir Space Bound (`SpaceLE`) -/

/-- Closed-form bit budget for a size-`K` reservoir on streams of length `≤ m` over
`Fin N × Fin (M + 1)`: `⌈log₂(m + 1)⌉ + K * ⌈log₂(N * (M + 1) + 1)⌉` bits. -/
def reservoirBits (N M K m : ℕ) : ℕ :=
  Nat.clog 2 (m + 1) + K * Nat.clog 2 (N * (M + 1) + 1)

/-- Monotonicity upper bound on `reservoirBits` in the reservoir size `K`. -/
theorem reservoirBits_cast_le {N M K m : ℕ} {B : ℝ} (hK : (K : ℝ) ≤ B) :
    (reservoirBits N M K m : ℝ) ≤
      (Nat.clog 2 (m + 1) : ℝ) + B * (Nat.clog 2 (N * (M + 1) + 1) : ℝ) := by
  simp only [reservoirBits, Nat.cast_add, Nat.cast_mul]
  have h2 := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (Nat.clog 2 (N * (M + 1) + 1)))
  linarith

/-- The randomized reservoir sampler uses at most `reservoirBits N M K m` bits of memory on
streams of length at most `m` (`O(K (log N + log M) + log m)` bits). -/
theorem reservoir_spaceLE {N M K mMax m : ℕ} (hm : m ≤ mMax) :
    (reservoirRandom (Fin N × Fin (M + 1)) K mMax).SpaceLE m (reservoirBits N M K m) := by
  intro A hA
  rw [reservoirRandom] at hA
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hA
  let φ : ReservoirState (Fin N × Fin (M + 1)) K →
      Fin (m + 1) × (Fin K → Option (Fin N × Fin (M + 1))) := fun st ↦
    (if h : st.1 < m + 1 then ⟨st.1, h⟩ else ⟨0, Nat.succ_pos m⟩, st.2)
  refine spaceLE_of_injOn_fintype φ ?_ ?_
  · rintro q₁ ⟨s₁, hs₁, rfl⟩ q₂ ⟨s₂, hs₂, rfl⟩ hφ
    have h1 := state_reservoirAlg K mMax ω s₁ (hs₁.trans hm)
    have h2 := state_reservoirAlg K mMax ω s₂ (hs₂.trans hm)
    rw [h1, h2] at hφ ⊢
    have hb1 : s₁.length < m + 1 := Nat.lt_succ_of_le hs₁
    have hb2 : s₂.length < m + 1 := Nat.lt_succ_of_le hs₂
    simp only [φ, dite_eq_left hb1, dite_eq_left hb2, Prod.mk.injEq, Fin.mk.injEq] at hφ
    exact Prod.ext hφ.1 hφ.2
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      reservoirBits, pow_add]
    refine Nat.mul_le_mul (Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)) ?_
    rw [Nat.mul_comm K, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num : 1 < 2) (N * (M + 1) + 1)) K

/-- Fraction of reservoir seeds on which `reservoirAlg` fails `HeavyHitEvent τ`. -/
theorem reservoir_heavyHit_dens_le {N M K mMax : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (s : List (Fin N × Fin (M + 1))) (hs : s.length ≤ mMax)
    [DecidablePred fun ω : ReservoirSeed mMax ↦
      ¬HeavyHitEvent τ s ((reservoirAlg K mMax ω).run s)] :
    (Finset.dens (Finset.univ.filter fun ω : ReservoirSeed mMax ↦
      ¬HeavyHitEvent τ s ((reservoirAlg K mMax ω).run s)) : ℝ) ≤
      (N : ℝ) ^ 2 * Real.exp (-(K : ℝ) * τ) := by
  have herr := reservoir_heavyHit_errorProb_le (N := N) (M := M) (K := K) (mMax := mMax) hτ s hs
  rwa [reservoirRandom, Randomized.errorProb_map_uniformOfFintype] at herr

/-- Per-seed `SpaceLE` bound for `reservoirAlg`. -/
theorem reservoir_spaceLE_seed {N M K mMax m : ℕ} (hm : m ≤ mMax) (ω : ReservoirSeed mMax) :
    (reservoirAlg (α := Fin N × Fin (M + 1)) K mMax ω).SpaceLE m (reservoirBits N M K m) := by
  refine reservoir_spaceLE (N := N) (M := M) (K := K) (mMax := mMax) hm _ ?_
  rw [reservoirRandom, PMF.mem_support_map_iff]
  exact ⟨ω, PMF.mem_support_uniformOfFintype _, rfl⟩

end Papers.arxiv_2604_20394
