module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Yamano, Tetsuo Shibuya, "Improved
   Approximation Ratios for the Shortest Common Superstring Problem with Reverse Complements",
   arXiv:2601.15814, https://arxiv.org/abs/2601.15814, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2026.15. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2601_15814.Periodicity

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic Semi-Infinite Strings and the Overlap Rotation Lemma (`arXiv:2601.15814`)

Periodic semi-infinite strings, minimal factors, overlaps with semi-infinite strings, and the
Overlap Rotation Lemma of Breslauer, Jiang, and Jiang (1997), following Section 2.2 of
Ryosuke Yamano and Tetsuo Shibuya, *"Improved Approximation Ratios for the Shortest Common
Superstring Problem with Reverse Complements"* (`arXiv:2601.15814`, `main.tex` lines 308–378).

## Main definitions

* `IsSemiInfFactor`, `IsPeriodicSemiInf`, `semiInfPeriod`, `semiInfFactor`: periodic
  semi-infinite strings and their minimal periods/factors.
* `rotateSemiInf`, `repeatSemiInf`: rotation `σ[k]` and periodic repetition `u^∞`.
* `StringSemiInfEquiv`, `IsSemiInfOverlap`, `ovSemiInf`: equivalence and overlap with
  semi-infinite strings.

## Main results

* `semiInfFactor_repeatSemiInf_of_isPrimitive`: for primitive `u`, `factor(u^∞) = u`.
* `overlap_rotation_lemma_nat`, `overlap_rotation_lemma`: Overlap Rotation Lemma
  (`lm:overlap rotation lemma`, `main.tex` lines 372–377).
-/

namespace Papers.arxiv_2601_15814

public section

section SemiInfinite

variable {α : Type*}

/-- A nonempty string `x` is a factor of a semi-infinite string `σ : ℕ → α` if `σ = x ++ σ`
(`main.tex` line 308). -/
def IsSemiInfFactor (σ : ℕ → α) (x : List α) : Prop :=
  x ≠ [] ∧ (∀ j (hj : j < x.length), σ j = x[j]) ∧ ∀ n : ℕ, σ (n + x.length) = σ n

/-- A semi-infinite string `σ` is periodic if it has a nonempty factor `x` (`main.tex` line 308). -/
def IsPeriodicSemiInf (σ : ℕ → α) : Prop :=
  ∃ x : List α, IsSemiInfFactor σ x

/-- The cyclic rotation `σ[k]` of a semi-infinite string `σ` (`main.tex` line 369, 0-indexed). -/
def rotateSemiInf (σ : ℕ → α) (k : ℕ) : ℕ → α :=
  fun n ↦ σ (n + k)

/-- The infinite repetition `u^∞` of a nonempty string `u`. -/
def repeatSemiInf (u : List α) (hu : u ≠ []) : ℕ → α :=
  fun n ↦ u[n % u.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hu))

theorem rotateSemiInf_apply (σ : ℕ → α) (k n : ℕ) :
    rotateSemiInf σ k n = σ (n + k) := by
  unfold rotateSemiInf; rfl

theorem repeatSemiInf_apply (u : List α) (hu : u ≠ []) (n : ℕ) :
    repeatSemiInf u hu n = u[n % u.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hu)) := by
  unfold repeatSemiInf; rfl

theorem repeatSemiInf_add_length (u : List α) (hu : u ≠ []) (n : ℕ) :
    repeatSemiInf u hu (n + u.length) = repeatSemiInf u hu n := by
  rw [repeatSemiInf_apply, repeatSemiInf_apply]
  congr 1
  exact Nat.add_mod_right n u.length

theorem isSemiInfFactor_iff_mod {σ : ℕ → α} {x : List α} :
    IsSemiInfFactor σ x ↔
      ∃ hx : x ≠ [],
        ∀ n : ℕ, σ n = x[n % x.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hx)) := by
  constructor
  · rintro ⟨hx, hinit, hper⟩
    refine ⟨hx, fun n ↦ ?_⟩
    have hx_pos : 0 < x.length := List.length_pos_iff.mpr hx
    induction n using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hlt : m < x.length
      · rw [hinit m hlt]
        congr 1
        exact (Nat.mod_eq_of_lt hlt).symm
      · have hsub : m = (m - x.length) + x.length := by omega
        rw [hsub, hper (m - x.length), ih (m - x.length) (by omega)]
        congr 1
        rw [Nat.add_mod_right]
  · rintro ⟨hx, hmod⟩
    refine ⟨hx, fun j hj ↦ ?_, fun n ↦ ?_⟩
    · rw [hmod j]; congr 1; exact Nat.mod_eq_of_lt hj
    · rw [hmod (n + x.length), hmod n]; congr 1; exact Nat.add_mod_right n x.length

theorem isSemiInfFactor_repeatSemiInf (u : List α) (hu : u ≠ []) :
    IsSemiInfFactor (repeatSemiInf u hu) u :=
  isSemiInfFactor_iff_mod.mpr ⟨hu, fun _ ↦ rfl⟩

theorem isPeriodicSemiInf_repeatSemiInf (u : List α) (hu : u ≠ []) :
    IsPeriodicSemiInf (repeatSemiInf u hu) :=
  ⟨u, isSemiInfFactor_repeatSemiInf u hu⟩

theorem isPeriodicSemiInf_rotate {σ : ℕ → α} (h : IsPeriodicSemiInf σ) (k : ℕ) :
    IsPeriodicSemiInf (rotateSemiInf σ k) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨hx_ne, hmod⟩ := isSemiInfFactor_iff_mod.mp hx
  refine ⟨x.rotate k, isSemiInfFactor_iff_mod.mpr ⟨by simpa using hx_ne, fun n ↦ ?_⟩⟩
  have hlen : (x.rotate k).length = x.length := List.length_rotate x k
  have hx_pos : 0 < x.length := List.length_pos_iff.mpr hx_ne
  unfold rotateSemiInf
  rw [hmod (n + k)]
  have hget : (x.rotate k)[n % (x.rotate k).length]'(Nat.mod_lt _ (by omega)) =
      x[(n + k) % x.length]'(Nat.mod_lt _ hx_pos) := by
    rw [List.getElem_rotate]
    congr 1
    simp only [hlen]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  exact hget.symm

/-- Minimal period `period(σ)` of a periodic semi-infinite string `σ` (`main.tex` line 309). -/
noncomputable def semiInfPeriod (σ : ℕ → α) (h : IsPeriodicSemiInf σ) : ℕ := by
  classical
  exact Nat.find (show ∃ p, ∃ x : List α, IsSemiInfFactor σ x ∧ x.length = p from
    let ⟨x, hx⟩ := h; ⟨x.length, x, hx, rfl⟩)

/-- Shortest factor `factor(σ)` of a periodic semi-infinite string `σ` (`main.tex` line 309). -/
noncomputable def semiInfFactor (σ : ℕ → α) (h : IsPeriodicSemiInf σ) : List α :=
  (List.range (semiInfPeriod σ h)).map σ

theorem semiInfPeriod_pos (σ : ℕ → α) (h : IsPeriodicSemiInf σ) : 0 < semiInfPeriod σ h := by
  classical
  have hex : ∃ p, ∃ x : List α, IsSemiInfFactor σ x ∧ x.length = p :=
    let ⟨x, hx⟩ := h; ⟨x.length, x, hx, rfl⟩
  obtain ⟨x, hx, hlen⟩ := Nat.find_spec hex
  have : semiInfPeriod σ h = x.length := hlen.symm
  rw [this]
  exact List.length_pos_iff.mpr hx.1

@[simp]
theorem semiInfFactor_length (σ : ℕ → α) (h : IsPeriodicSemiInf σ) :
    (semiInfFactor σ h).length = semiInfPeriod σ h := by
  simp [semiInfFactor]

theorem isSemiInfFactor_semiInfFactor (σ : ℕ → α) (h : IsPeriodicSemiInf σ) :
    IsSemiInfFactor σ (semiInfFactor σ h) := by
  classical
  have hex : ∃ p, ∃ x : List α, IsSemiInfFactor σ x ∧ x.length = p :=
    let ⟨x, hx⟩ := h; ⟨x.length, x, hx, rfl⟩
  obtain ⟨x, hx, hlen⟩ := Nat.find_spec hex
  have hxeq : x = semiInfFactor σ h := by
    apply List.ext_getElem
    · rw [semiInfFactor_length]; exact hlen
    · intro i hi1 hi2
      simp only [semiInfFactor, List.getElem_map, List.getElem_range]
      exact (hx.2.1 i hi1).symm
  exact hxeq ▸ hx

theorem semiInfPeriod_le_of_isSemiInfFactor {σ : ℕ → α} (h : IsPeriodicSemiInf σ)
    {x : List α} (hx : IsSemiInfFactor σ x) :
    semiInfPeriod σ h ≤ x.length := by
  classical
  have hex : ∃ p, ∃ y : List α, IsSemiInfFactor σ y ∧ y.length = p := ⟨x.length, x, hx, rfl⟩
  exact Nat.find_min' hex ⟨x, hx, rfl⟩

/-- Periodic invariance modulo `semiInfPeriod σ h`. -/
theorem semiInf_eq_of_mod_eq {σ : ℕ → α} (h : IsPeriodicSemiInf σ)
    {x y : ℕ} (hxy : x % semiInfPeriod σ h = y % semiInfPeriod σ h) :
    σ x = σ y := by
  have hmod := (isSemiInfFactor_iff_mod.mp (isSemiInfFactor_semiInfFactor σ h)).2
  rw [hmod x, hmod y]
  congr 1
  simp only [semiInfFactor_length]
  exact hxy

/-- `semiInfPeriod σ h` divides the length of every factor of `σ`. -/
theorem semiInfPeriod_dvd_of_isSemiInfFactor {σ : ℕ → α} (h : IsPeriodicSemiInf σ)
    {x : List α} (hx : IsSemiInfFactor σ x) :
    semiInfPeriod σ h ∣ x.length := by
  set q := semiInfPeriod σ h with hq_def
  set p := x.length with hp_def
  set d := Nat.gcd p q
  have hq_pos : 0 < q := semiInfPeriod_pos σ h
  have hp_pos : 0 < p := List.length_pos_iff.mpr hx.1
  have hf := isSemiInfFactor_semiInfFactor σ h
  let w := (List.range (p + q)).map σ
  have hw_len : w.length = p + q := by simp [w]
  have hwp : HasPeriod w p := hasPeriod_mk hp_pos fun i hi ↦ by
    rw [hw_len] at hi
    simp only [w, List.getElem?_map, List.getElem?_range (show i < p + q by omega),
      List.getElem?_range hi, Option.map_some]
    congr 1
    exact (hx.2.2 i).symm
  have hwq : HasPeriod w q := hasPeriod_mk hq_pos fun i hi ↦ by
    rw [hw_len] at hi
    simp only [w, List.getElem?_map, List.getElem?_range (show i < p + q by omega),
      List.getElem?_range hi, Option.map_some]
    congr 1
    have hfl : (semiInfFactor σ h).length = q := semiInfFactor_length σ h
    have := hf.2.2 i
    rw [hfl] at this
    exact this.symm
  have hwd : HasPeriod w d := fine_wilf hwp hwq (by rw [hw_len]; omega)
  have hσ_d : ∀ n, σ (n + d) = σ n := by
    intro n
    have h1 : σ n = σ (n % q) := semiInf_eq_of_mod_eq h (Nat.mod_mod n q).symm
    have h2 : σ (n + d) = σ (n % q + d) :=
      semiInf_eq_of_mod_eq h (by rw [Nat.add_mod n d, Nat.add_mod (n % q) d, Nat.mod_mod])
    rw [h1, h2]
    have hlt1 : n % q < q := Nat.mod_lt n hq_pos
    have hd_le : d ≤ p := Nat.gcd_le_left q hp_pos
    have hlt2 : n % q + d < p + q := by omega
    have hlt3 : n % q < p + q := by omega
    have hget := hwd.getElem?_eq (i := n % q) (by rw [hw_len]; exact hlt2)
    simp only [w, List.getElem?_map, List.getElem?_range hlt3, List.getElem?_range hlt2,
      Option.map_some, Option.some.injEq] at hget
    exact hget.symm
  have hfac_d : IsSemiInfFactor σ ((List.range d).map σ) := by
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right p hq_pos
    refine ⟨by simp; omega, fun j hj ↦ ?_, fun n ↦ ?_⟩
    · simp only [List.length_map, List.length_range] at hj
      simp [List.getElem_map, List.getElem_range]
    · simp only [List.length_map, List.length_range]
      exact hσ_d n
  have hle := semiInfPeriod_le_of_isSemiInfFactor h hfac_d
  simp only [List.length_map, List.length_range] at hle
  have hd_eq_q : d = q := le_antisymm (Nat.gcd_le_right p hq_pos) hle
  rw [← hd_eq_q]
  exact Nat.gcd_dvd_left p q

/-- If `u` is primitive, then `semiInfFactor (repeatSemiInf u hu) = u`. -/
theorem semiInfFactor_repeatSemiInf_of_isPrimitive {u : List α} (hu : IsPrimitive u) :
    semiInfFactor (repeatSemiInf u hu.ne_nil)
      (isPeriodicSemiInf_repeatSemiInf u hu.ne_nil) = u := by
  set h := isPeriodicSemiInf_repeatSemiInf u hu.ne_nil
  have hfac := isSemiInfFactor_repeatSemiInf u hu.ne_nil
  have hdvd := semiInfPeriod_dvd_of_isSemiInfFactor h hfac
  obtain ⟨k, hk⟩ := hdvd
  set f := semiInfFactor (repeatSemiInf u hu.ne_nil) h with hf_def
  have hf_len : f.length = semiInfPeriod (repeatSemiInf u hu.ne_nil) h := semiInfFactor_length _ h
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have h0 : u.length = 0 := by simpa using hk
      have hpos_u := List.length_pos_iff.mpr hu.ne_nil
      omega
    · exact hpos
  have hu_eq : u = (List.replicate k f).flatten := by
    apply List.ext_getElem?
    intro i
    have hf_ne : f ≠ [] := (isSemiInfFactor_semiInfFactor _ h).1
    have hfl_eq : (List.replicate k f).flatten.length = u.length := by
      rw [replicate_flatten_length, hf_len, Nat.mul_comm, ← hk]
    by_cases hi : i < u.length
    · rw [replicate_flatten_getElem? k f i (by rw [hf_len, Nat.mul_comm]; omega)]
      have hmod1 := (isSemiInfFactor_iff_mod.mp (isSemiInfFactor_semiInfFactor _ h)).2 i
      have hmod2 := (isSemiInfFactor_iff_mod.mp hfac).2 i
      have heq := hmod2.symm.trans hmod1
      rw [List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hf_ne))]
      congr 1
      have hmod_u : i % u.length = i := Nat.mod_eq_of_lt hi
      have heq' : u[i]'hi = f[i % f.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hf_ne)) := by
        simpa [hmod_u, hf_def] using heq
      exact heq'
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [hfl_eq]; omega)]
  have hk1 : k = 1 := hu.eq_one hk_pos hu_eq
  subst hk1
  simpa using hu_eq.symm

theorem semiInfPeriod_rotate (σ : ℕ → α) (h : IsPeriodicSemiInf σ) (k : ℕ) :
    semiInfPeriod (rotateSemiInf σ k) (isPeriodicSemiInf_rotate h k) = semiInfPeriod σ h := by
  apply le_antisymm
  · have hf := isSemiInfFactor_semiInfFactor σ h
    have hf_mod := (isSemiInfFactor_iff_mod.mp hf).2
    have hfac_rot : IsSemiInfFactor (rotateSemiInf σ k) ((semiInfFactor σ h).rotate k) := by
      refine isSemiInfFactor_iff_mod.mpr ⟨by simpa using hf.1, fun n ↦ ?_⟩
      unfold rotateSemiInf
      rw [hf_mod (n + k)]
      have hlen : ((semiInfFactor σ h).rotate k).length = (semiInfFactor σ h).length :=
        List.length_rotate _ k
      have hpos : 0 < (semiInfFactor σ h).length := List.length_pos_iff.mpr hf.1
      have hget : ((semiInfFactor σ h).rotate k)[n % ((semiInfFactor σ h).rotate k).length]'(
          Nat.mod_lt _ (by omega)) =
          (semiInfFactor σ h)[(n + k) % (semiInfFactor σ h).length]'(Nat.mod_lt _ hpos) := by
        rw [List.getElem_rotate]
        congr 1
        simp only [hlen]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hget.symm
    have hle := semiInfPeriod_le_of_isSemiInfFactor (isPeriodicSemiInf_rotate h k) hfac_rot
    simpa [List.length_rotate] using hle
  · set q := semiInfPeriod σ h with hq_def
    have hq_pos : 0 < q := semiInfPeriod_pos σ h
    have hf' := isSemiInfFactor_semiInfFactor (rotateSemiInf σ k) (isPeriodicSemiInf_rotate h k)
    have hback : rotateSemiInf (rotateSemiInf σ k) (q - k % q) = σ := by
      funext n
      unfold rotateSemiInf
      refine semiInf_eq_of_mod_eq h ?_
      have hdiv := Nat.div_add_mod k q
      have hlt := Nat.mod_lt k hq_pos
      have hmul : k + (q - k % q) = (k / q + 1) * q := by
        have : q * (k / q) + k % q = k := hdiv
        have : (k / q + 1) * q = q * (k / q) + q := by ring
        omega
      have heq : n + (q - k % q) + k = n + (k / q + 1) * q := by omega
      rw [← hq_def, heq, Nat.add_mul_mod_self_right]
    have hf'_mod := (isSemiInfFactor_iff_mod.mp hf').2
    have hfac_orig : IsSemiInfFactor σ
        ((semiInfFactor (rotateSemiInf σ k) (isPeriodicSemiInf_rotate h k)).rotate
          (q - k % q)) := by
      refine isSemiInfFactor_iff_mod.mpr ⟨by simpa using hf'.1, fun n ↦ ?_⟩
      have h1 : σ n = rotateSemiInf σ k (n + (q - k % q)) := (congrFun hback n).symm
      rw [h1, hf'_mod (n + (q - k % q))]
      have hlen : ((semiInfFactor (rotateSemiInf σ k) (isPeriodicSemiInf_rotate h k)).rotate
          (q - k % q)).length =
          (semiInfFactor (rotateSemiInf σ k) (isPeriodicSemiInf_rotate h k)).length :=
        List.length_rotate _ _
      have hpos : 0 < (semiInfFactor (rotateSemiInf σ k) (isPeriodicSemiInf_rotate h k)).length :=
        List.length_pos_iff.mpr hf'.1
      set f' := semiInfFactor (rotateSemiInf σ k) (isPeriodicSemiInf_rotate h k)
      have hget : (f'.rotate (q - k % q))[n % (f'.rotate (q - k % q)).length]'(
          Nat.mod_lt _ (by omega)) =
          f'[(n + (q - k % q)) % f'.length]'(Nat.mod_lt _ hpos) := by
        rw [List.getElem_rotate]
        congr 1
        simp only [hlen]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hget.symm
    have hle := semiInfPeriod_le_of_isSemiInfFactor h hfac_orig
    simpa [List.length_rotate] using hle

theorem semiInfFactor_rotate (σ : ℕ → α) (h : IsPeriodicSemiInf σ) (k : ℕ) :
    semiInfFactor (rotateSemiInf σ k) (isPeriodicSemiInf_rotate h k) =
      (semiInfFactor σ h).rotate k := by
  apply List.ext_getElem
  · rw [semiInfFactor_length, List.length_rotate, semiInfFactor_length, semiInfPeriod_rotate]
  · intro i hi1 hi2
    simp only [semiInfFactor, List.getElem_map, List.getElem_range]
    unfold rotateSemiInf
    rw [List.getElem_rotate]
    have hmod := (isSemiInfFactor_iff_mod.mp (isSemiInfFactor_semiInfFactor σ h)).2 (i + k)
    simpa [semiInfFactor] using hmod

/-- A finite string `s` is equivalent to a periodic semi-infinite string `σ` if their minimal
factors are cyclic shifts (`main.tex` lines 311–313). -/
def StringSemiInfEquiv [DecidableEq α] (s : List α) (σ : ℕ → α) (h : IsPeriodicSemiInf σ) : Prop :=
  IsCyclicShift (factor s) (semiInfFactor σ h)

theorem stringSemiInfEquiv_iff [DecidableEq α] {s : List α} {σ : ℕ → α}
    {h : IsPeriodicSemiInf σ} :
    StringSemiInfEquiv s σ h ↔ IsCyclicShift (factor s) (semiInfFactor σ h) :=
  Iff.rfl

/-- A string `v` is an overlap from finite `s` into semi-infinite `σ` if `v` is a suffix of `s`
and a prefix of `σ`. -/
def IsSemiInfOverlap (s v : List α) (σ : ℕ → α) : Prop :=
  v <:+ s ∧ ∀ j (hj : j < v.length), v[j] = σ j

/-- Overlap length `ov(s, σ)`: length of the longest suffix of `s` that is a prefix of `σ`. -/
def ovSemiInf [DecidableEq α] (s : List α) (σ : ℕ → α) : ℕ :=
  ((Finset.range (s.length + 1)).filter
    (fun k ↦ s.drop (s.length - k) = (List.range k).map σ)).sup id

theorem ovSemiInf_le_length [DecidableEq α] (s : List α) (σ : ℕ → α) :
    ovSemiInf s σ ≤ s.length := by
  unfold ovSemiInf
  refine Finset.sup_le (fun k hk ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_range, id_eq] at hk ⊢
  omega

theorem drop_eq_prefix_ovSemiInf [DecidableEq α] (s : List α) (σ : ℕ → α) :
    s.drop (s.length - ovSemiInf s σ) = (List.range (ovSemiInf s σ)).map σ := by
  let S := (Finset.range (s.length + 1)).filter
    (fun k ↦ s.drop (s.length - k) = (List.range k).map σ)
  have h0 : 0 ∈ S := by simp [S]
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
  have hmem : ovSemiInf s σ ∈ S := by simpa [ovSemiInf, S, hmax] using hk
  simp only [S, Finset.mem_filter] at hmem
  exact hmem.2

theorem le_ovSemiInf_of_isSemiInfOverlap [DecidableEq α] {s v : List α} {σ : ℕ → α}
    (h : IsSemiInfOverlap s v σ) : v.length ≤ ovSemiInf s σ := by
  rcases h with ⟨⟨u, rfl⟩, hpref⟩
  have hmem : v.length ∈ (Finset.range ((u ++ v).length + 1)).filter
      (fun k ↦ (u ++ v).drop ((u ++ v).length - k) = (List.range k).map σ) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by simp; omega, ?_⟩
    rw [List.length_append, Nat.add_sub_cancel, List.drop_left]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      exact hpref j hj1
  exact Finset.le_sup (f := id) hmem

/-- If `x` is a prefix of `σ`, then `ov(s, x) ≤ ov(s, σ)`. -/
theorem ov_le_ovSemiInf_of_prefix [DecidableEq α] {s x : List α} {σ : ℕ → α}
    (hx : ∀ j (hj : j < x.length), x[j] = σ j) :
    ov s x ≤ ovSemiInf s σ := by
  have hov : IsSemiInfOverlap s (ovStr s x) σ := by
    refine ⟨⟨pref s x, pref_append_ovStr s x⟩, fun j hj ↦ ?_⟩
    rw [ovStr_length] at hj
    have hlt : j < x.length := lt_of_lt_of_le hj (ov_le_right s x)
    have hget : (ovStr s x)[j]'(by rw [ovStr_length]; exact hj) = x[j]'hlt := by
      have h1 : (ovStr s x)[j]? = (x.take (ov s x))[j]? := by rw [ovStr_eq_take]
      rw [List.getElem?_take_of_lt hj, List.getElem?_eq_getElem (by rw [ovStr_length]; exact hj),
        List.getElem?_eq_getElem hlt] at h1
      exact Option.some.inj h1
    rw [hget, hx j hlt]
  simpa [ovStr_length] using le_ovSemiInf_of_isSemiInfOverlap hov

/-! #### Proof of the Overlap Rotation Lemma (Breslauer–Jiang–Jiang 1997) -/

/-- Longest common prefix of two rotations `a` and `b` of `σ`, capped at `q`. -/
private def rotLcp [DecidableEq α] (σ : ℕ → α) (q a b : ℕ) : ℕ :=
  ((Finset.range (q + 1)).filter (fun m ↦ ∀ i < m, σ (a + i) = σ (b + i))).sup id

private theorem rotLcp_spec [DecidableEq α] {σ : ℕ → α} {q a b : ℕ}
    (hdiff : ∃ i < q, σ (a + i) ≠ σ (b + i)) :
    rotLcp σ q a b < q ∧
    (∀ i < rotLcp σ q a b, σ (a + i) = σ (b + i)) ∧
    σ (a + rotLcp σ q a b) ≠ σ (b + rotLcp σ q a b) := by
  let S := (Finset.range (q + 1)).filter (fun m ↦ ∀ i < m, σ (a + i) = σ (b + i))
  have h0 : 0 ∈ S := by simp [S]
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
  have hmem : rotLcp σ q a b ∈ S := by simpa [rotLcp, S, hmax] using hm
  simp only [S, Finset.mem_filter, Finset.mem_range] at hmem
  have hlt : rotLcp σ q a b < q := by
    rcases hdiff with ⟨j, hjq, hjne⟩
    by_contra hge
    push Not at hge
    exact hjne (hmem.2 j (lt_of_lt_of_le hjq hge))
  have hne : σ (a + rotLcp σ q a b) ≠ σ (b + rotLcp σ q a b) := by
    intro heq
    have hmem' : rotLcp σ q a b + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun i hi ↦ ?_⟩
      by_cases hil : i < rotLcp σ q a b
      · exact hmem.2 i hil
      · have : i = rotLcp σ q a b := by omega
        rw [this]; exact heq
    have hle : rotLcp σ q a b + 1 ≤ rotLcp σ q a b := Finset.le_sup (f := id) hmem'
    omega
  exact ⟨hlt, hmem.2, hne⟩

private theorem le_rotLcp [DecidableEq α] {σ : ℕ → α} {q a b m : ℕ}
    (hm : m ≤ q) (heq : ∀ i < m, σ (a + i) = σ (b + i)) :
    m ≤ rotLcp σ q a b := by
  have hmem : m ∈ (Finset.range (q + 1)).filter (fun k ↦ ∀ i < k, σ (a + i) = σ (b + i)) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, heq⟩
  exact Finset.le_sup (f := id) hmem

/-- Helper for modular congruence of sums with a pre-reduced summand. -/
private theorem add_mod_eq_of_mod_eq {q x y z : ℕ} (h : x % q = y % q) :
    (x + z) % q = (y + z) % q := by
  rw [Nat.add_mod x z, Nat.add_mod y z, h]

/-- Distinct rotations modulo `q = semiInfPeriod σ h` differ within the first `q` characters. -/
private theorem exists_diff_of_mod_ne {σ : ℕ → α} (h : IsPeriodicSemiInf σ)
    {a b : ℕ} (hne : a % semiInfPeriod σ h ≠ b % semiInfPeriod σ h) :
    ∃ i < semiInfPeriod σ h, σ (a + i) ≠ σ (b + i) := by
  set q := semiInfPeriod σ h with hq_def
  have hq_pos : 0 < q := semiInfPeriod_pos σ h
  by_contra hall
  push Not at hall
  have hσ_mod : ∀ x y, x % q = y % q → σ x = σ y :=
    fun x y hxy ↦ semiInf_eq_of_mod_eq h hxy
  set r := if a % q < b % q then b % q - a % q else a % q - b % q
  have hr_pos : 0 < r := by dsimp [r]; split_ifs <;> omega
  have hr_lt : r < q := by
    have ha := Nat.mod_lt a hq_pos; have hb := Nat.mod_lt b hq_pos
    dsimp [r]; split_ifs <;> omega
  have hshift : ∀ t, σ (a + t) = σ (b + t) := by
    intro t
    have h1 : σ (a + t) = σ (a + t % q) :=
      hσ_mod _ _ (by rw [Nat.add_mod a t, Nat.add_mod a (t % q), Nat.mod_mod])
    have h2 : σ (b + t) = σ (b + t % q) :=
      hσ_mod _ _ (by rw [Nat.add_mod b t, Nat.add_mod b (t % q), Nat.mod_mod])
    rw [h1, h2]
    exact hall (t % q) (Nat.mod_lt t hq_pos)
  have hσ_per : ∀ n, σ (n + r) = σ n := by
    intro n
    dsimp [r]
    split_ifs with hlt
    · set t := q - a % q + n
      have ha_lt := Nat.mod_lt a hq_pos
      have hb_lt := Nat.mod_lt b hq_pos
      have h1 : (a + t) % q = n % q := by
        have hdiv := Nat.div_add_mod a q
        have hmul : (a / q + 1) * q = q * (a / q) + q := by ring
        have heq : a + t = n + (a / q + 1) * q := by omega
        rw [heq, Nat.add_mul_mod_self_right]
      have h2 : (b + t) % q = (n + (b % q - a % q)) % q := by
        have hdiv := Nat.div_add_mod b q
        have hmul : (b / q + 1) * q = q * (b / q) + q := by ring
        have heq : b + t = (n + (b % q - a % q)) + (b / q + 1) * q := by omega
        rw [heq, Nat.add_mul_mod_self_right]
      exact (hσ_mod _ _ h2).symm.trans ((hshift t).symm.trans (hσ_mod _ _ h1))
    · set t := q - b % q + n
      have ha_lt := Nat.mod_lt a hq_pos
      have hb_lt := Nat.mod_lt b hq_pos
      have h1 : (b + t) % q = n % q := by
        have hdiv := Nat.div_add_mod b q
        have hmul : (b / q + 1) * q = q * (b / q) + q := by ring
        have heq : b + t = n + (b / q + 1) * q := by omega
        rw [heq, Nat.add_mul_mod_self_right]
      have h2 : (a + t) % q = (n + (a % q - b % q)) % q := by
        have hdiv := Nat.div_add_mod a q
        have hmul : (a / q + 1) * q = q * (a / q) + q := by ring
        have heq : a + t = (n + (a % q - b % q)) + (a / q + 1) * q := by omega
        rw [heq, Nat.add_mul_mod_self_right]
      exact (hσ_mod _ _ h2).symm.trans ((hshift t).trans (hσ_mod _ _ h1))
  have hfac_r : IsSemiInfFactor σ ((List.range r).map σ) := by
    refine ⟨by simp; omega, fun j hj ↦ ?_, fun n ↦ ?_⟩
    · simp only [List.length_map, List.length_range] at hj
      simp [List.getElem_map, List.getElem_range]
    · simp only [List.length_map, List.length_range]
      exact hσ_per n
  have hle := semiInfPeriod_le_of_isSemiInfFactor h hfac_r
  simp only [List.length_map, List.length_range] at hle
  omega

/-- Key combinatorial core of the Overlap Rotation Lemma: every periodic semi-infinite string `σ`
of minimal period `q ≥ 2` admits a rotation `k < q` whose LCP with every other distinct rotation
is at most `q / 2`. -/
private theorem exists_good_rotation_lcp [DecidableEq α] {σ : ℕ → α} (h : IsPeriodicSemiInf σ)
    (hq2 : 2 ≤ semiInfPeriod σ h) :
    ∃ k < semiInfPeriod σ h, ∀ r : ℕ, 0 < r → r < semiInfPeriod σ h →
      2 * rotLcp σ (semiInfPeriod σ h) k (k + r) ≤ semiInfPeriod σ h := by
  set q := semiInfPeriod σ h with hq_def
  set u := semiInfFactor σ h
  have hq_pos : 0 < q := by omega
  have hf := isSemiInfFactor_semiInfFactor σ h
  have hmod := (isSemiInfFactor_iff_mod.mp hf).2
  have hσ_mod : ∀ x y, x % q = y % q → σ x = σ y :=
    fun x y hxy ↦ semiInf_eq_of_mod_eq h hxy
  let rank : α → ℕ := fun c ↦ u.idxOf c
  have hrank_mem : ∀ n, σ n ∈ u := by
    intro n
    rw [hmod n]
    exact List.getElem_mem _
  have hrank_inj : ∀ n m, rank (σ n) = rank (σ m) ↔ σ n = σ m := by
    intro n m
    constructor
    · intro heq
      have h1 : u[u.idxOf (σ n)]'(List.idxOf_lt_length_iff.mpr (hrank_mem n)) = σ n :=
        List.getElem_idxOf _
      have h2 : u[u.idxOf (σ m)]'(List.idxOf_lt_length_iff.mpr (hrank_mem m)) = σ m :=
        List.getElem_idxOf _
      rw [← h1, ← h2]
      congr 1
    · intro heq; rw [heq]
  let ltRot : Fin q → Fin q → Prop := fun a b ↦
    a ≠ b ∧ rank (σ (a.val + rotLcp σ q a.val b.val)) < rank (σ (b.val + rotLcp σ q a.val b.val))
  have hrotLcp_symm : ∀ a b, rotLcp σ q a b = rotLcp σ q b a := by
    intro a b
    unfold rotLcp
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _
    exact ⟨fun h i hi ↦ (h i hi).symm, fun h i hi ↦ (h i hi).symm⟩
  have hdiff_fin : ∀ x y : Fin q, x ≠ y → ∃ i < q, σ (x.val + i) ≠ σ (y.val + i) := by
    intro x y hxy
    have hmod_ne : x.val % q ≠ y.val % q := by
      rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
      exact fun heq ↦ hxy (Fin.ext heq)
    simpa [← hq_def] using exists_diff_of_mod_ne h hmod_ne
  have hlt_trich : ∀ a b : Fin q, a ≠ b → ltRot a b ∨ ltRot b a := by
    intro a b hab
    have hsp := rotLcp_spec (hdiff_fin a b hab)
    have hne : rank (σ (a.val + rotLcp σ q a.val b.val)) ≠
        rank (σ (b.val + rotLcp σ q a.val b.val)) :=
      fun heq ↦ hsp.2.2 ((hrank_inj _ _).mp heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hab, hlt⟩
    · exact Or.inr ⟨hab.symm, by rw [hrotLcp_symm]; exact hgt⟩
  have hlt_irrefl : ∀ a : Fin q, ¬ ltRot a a := fun a h ↦ h.1 rfl
  have hlt_trans : ∀ a b c : Fin q, ltRot a b → ltRot b c → ltRot a c := by
    intro a b c hab hbc
    have sp_ab := rotLcp_spec (hdiff_fin a b hab.1)
    have sp_bc := rotLcp_spec (hdiff_fin b c hbc.1)
    set m1 := rotLcp σ q a.val b.val with hm1_def
    set m2 := rotLcp σ q b.val c.val with hm2_def
    have hac : a ≠ c := by
      intro h_eq; subst h_eq
      have h1 : rank (σ (a.val + m1)) < rank (σ (b.val + m1)) := hab.2
      have h2 : rank (σ (b.val + m1)) < rank (σ (a.val + m1)) := by
        have := hbc.2
        rwa [hrotLcp_symm b.val a.val, ← hm1_def] at this
      omega
    have sp_ac := rotLcp_spec (hdiff_fin a c hac)
    set m3 := rotLcp σ q a.val c.val with hm3_def
    refine ⟨hac, ?_⟩
    change rank (σ (a.val + m3)) < rank (σ (c.val + m3))
    have hab2 : rank (σ (a.val + m1)) < rank (σ (b.val + m1)) := hab.2
    have hbc2 : rank (σ (b.val + m2)) < rank (σ (c.val + m2)) := hbc.2
    by_cases h12 : m1 < m2
    · have hm3 : m3 = m1 := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          exact sp_ab.2.2 ((sp_ac.2.1 m1 hgt).trans (sp_bc.2.1 m1 h12).symm)
        · exact le_rotLcp (le_of_lt sp_ab.1)
            (fun i hi ↦ (sp_ab.2.1 i hi).trans (sp_bc.2.1 i (lt_trans hi h12)))
      rw [hm3, ← sp_bc.2.1 m1 h12]
      exact hab2
    · by_cases h21 : m2 < m1
      · have hm3 : m3 = m2 := by
          apply le_antisymm
          · by_contra hgt; push Not at hgt
            exact sp_bc.2.2 ((sp_ab.2.1 m2 h21).symm.trans (sp_ac.2.1 m2 hgt))
          · exact le_rotLcp (le_of_lt sp_bc.1)
              (fun i hi ↦ (sp_ab.2.1 i (lt_trans hi h21)).trans (sp_bc.2.1 i hi))
        rw [hm3, sp_ab.2.1 m2 h21]
        exact hbc2
      · have heqm : m1 = m2 := by omega
        have hlt_ac : rank (σ (a.val + m1)) < rank (σ (c.val + m1)) :=
          lt_trans hab2 (heqm ▸ hbc2)
        have hm3 : m3 = m1 := by
          apply le_antisymm
          · by_contra hgt; push Not at hgt
            have heq1 := sp_ac.2.1 m1 hgt
            rw [heq1] at hlt_ac
            exact lt_irrefl _ hlt_ac
          · exact le_rotLcp (le_of_lt sp_ab.1)
              (fun i hi ↦ (sp_ab.2.1 i hi).trans (sp_bc.2.1 i (heqm ▸ hi)))
        rw [hm3]
        exact hlt_ac
  -- Find minimum `a` and maximum `b` of `Fin q` under strict total order `ltRot`
  have exists_min_max : (∃ a : Fin q, ∀ x : Fin q, x ≠ a → ltRot a x) ∧
      (∃ b : Fin q, ∀ x : Fin q, x ≠ b → ltRot x b) := by
    have fin_extrema : ∀ (R : Fin q → Fin q → Prop),
        (∀ x y, x ≠ y → R x y ∨ R y x) → (∀ x, ¬ R x x) → (∀ x y z, R x y → R y z → R x z) →
        ∀ (S : Finset (Fin q)), S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, x ≠ m → R m x := by
      intro R htri hirr htr S hne
      induction S using Finset.induction_on with
      | empty => exact absurd hne Finset.not_nonempty_empty
      | insert c s hcs ih =>
        by_cases hs : s.Nonempty
        · obtain ⟨m, hms, hmmin⟩ := ih hs
          have hcm : c ≠ m := fun h ↦ hcs (h ▸ hms)
          rcases htri c m hcm with hlt | hgt
          · refine ⟨c, Finset.mem_insert_self c s, fun x hx hxc ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact absurd rfl hxc
            · by_cases hxm : x = m
              · subst hxm; exact hlt
              · exact htr c m x hlt (hmmin x hxs hxm)
          · refine ⟨m, Finset.mem_insert_of_mem hms, fun x hx hxm ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact hgt
            · exact hmmin x hxs hxm
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          exact ⟨c, Finset.mem_singleton_self c, fun x hx hxc ↦
            absurd (Finset.mem_singleton.mp hx) hxc⟩
    have huniv : (Finset.univ : Finset (Fin q)).Nonempty :=
      ⟨⟨0, hq_pos⟩, Finset.mem_univ _⟩
    obtain ⟨a, _, ha⟩ := fin_extrema ltRot hlt_trich hlt_irrefl hlt_trans Finset.univ huniv
    obtain ⟨b, _, hb⟩ := fin_extrema (fun x y ↦ ltRot y x)
      (fun x y h ↦ (hlt_trich x y h).symm) hlt_irrefl
      (fun x y z h1 h2 ↦ hlt_trans z y x h2 h1) Finset.univ huniv
    exact ⟨⟨a, fun x hx ↦ ha x (Finset.mem_univ x) hx⟩,
      ⟨b, fun x hx ↦ hb x (Finset.mem_univ x) hx⟩⟩
  obtain ⟨⟨a, ha_min⟩, ⟨b, hb_max⟩⟩ := exists_min_max
  have hab : a ≠ b := by
    intro h_eq; subst h_eq
    have hex : ∃ c : Fin q, c ≠ a := by
      by_cases ha0 : a.val = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      · exact ⟨⟨0, hq_pos⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    obtain ⟨c, hca⟩ := hex
    exact hlt_irrefl a (hlt_trans a c a (ha_min c hca) (hb_max c hca))
  set d₁ := (b.val + q - a.val) % q
  set d₂ := (a.val + q - b.val) % q
  have hd_sum : d₁ + d₂ = q := by
    have ha_lt := a.isLt; have hb_lt := b.isLt
    have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    dsimp [d₁, d₂]
    by_cases hlt : a.val < b.val
    · have h1 : (b.val + q - a.val) % q = b.val - a.val := by
        have : b.val + q - a.val = (b.val - a.val) + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (a.val + q - b.val) % q = a.val + q - b.val := Nat.mod_eq_of_lt (by omega)
      omega
    · have h1 : (b.val + q - a.val) % q = b.val + q - a.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (a.val + q - b.val) % q = a.val - b.val := by
        have : a.val + q - b.val = (a.val - b.val) + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have had1 : (a.val + d₁) % q = b.val % q := by
    have ha_lt := a.isLt; have hb_lt := b.isLt
    rw [Nat.mod_eq_of_lt hb_lt]
    dsimp [d₁]
    by_cases hlt : a.val < b.val
    · have h1 : (b.val + q - a.val) % q = b.val - a.val := by
        have : b.val + q - a.val = (b.val - a.val) + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb_lt]
    · have h1 : (b.val + q - a.val) % q = b.val + q - a.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, show a.val + (b.val + q - a.val) = b.val + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hb_lt]
  have hbd2 : (b.val + d₂) % q = a.val % q := by
    have ha_lt := a.isLt; have hb_lt := b.isLt
    rw [Nat.mod_eq_of_lt ha_lt]
    dsimp [d₂]
    by_cases hlt : b.val < a.val
    · have h1 : (a.val + q - b.val) % q = a.val - b.val := by
        have : a.val + q - b.val = (a.val - b.val) + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show b.val + (a.val - b.val) = a.val by omega, Nat.mod_eq_of_lt ha_lt]
    · have h1 : (a.val + q - b.val) % q = a.val + q - b.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, show b.val + (a.val + q - b.val) = a.val + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt ha_lt]
  -- Helper: shifting any `x : Fin q` by `0 < r < q` gives a distinct element of `Fin q`
  have shift_ne : ∀ (x : Fin q) (r : ℕ), 0 < r → r < q →
      (⟨(x.val + r) % q, Nat.mod_lt _ hq_pos⟩ : Fin q) ≠ x := by
    intro x r hr0 hrq heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    have hx_lt := x.isLt
    by_cases hlt : x.val + r < q
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hsub : (x.val + r) % q = x.val + r - q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hval; omega
  have lcp_mod_right : ∀ (x : Fin q) (r : ℕ),
      rotLcp σ q x.val (x.val + r) = rotLcp σ q x.val ((x.val + r) % q) := by
    intro x r
    unfold rotLcp; congr 1; ext m
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _
    refine forall₂_congr (fun i _ ↦ ?_)
    have hσ : σ (x.val + r + i) = σ ((x.val + r) % q + i) :=
      hσ_mod _ _ (add_mod_eq_of_mod_eq (Nat.mod_mod _ _).symm)
    rw [hσ]
  -- Claim 1: for all `0 < r < q`, `rotLcp σ q a (a + r) < d₁`
  have hclaim1 : ∀ r, 0 < r → r < q → rotLcp σ q a.val (a.val + r) < d₁ := by
    intro r hr0 hrq
    set ar : Fin q := ⟨(a.val + r) % q, Nat.mod_lt _ hq_pos⟩
    set br : Fin q := ⟨(b.val + r) % q, Nat.mod_lt _ hq_pos⟩
    have har_ne : ar ≠ a := shift_ne a r hr0 hrq
    have hbr_ne : br ≠ b := shift_ne b r hr0 hrq
    rw [lcp_mod_right a r]
    change rotLcp σ q a.val ar.val < d₁
    set m := rotLcp σ q a.val ar.val with hm_def
    have hlt_a : rank (σ (a.val + m)) < rank (σ (ar.val + m)) := (ha_min ar har_ne).2
    have hsp_a := rotLcp_spec (hdiff_fin a ar har_ne.symm)
    rw [← hm_def] at hsp_a
    by_contra hge
    push Not at hge
    have hshift_b : ∀ t, σ (b.val + t) = σ (a.val + (d₁ + t)) := fun t ↦
      hσ_mod _ _ (by rw [← Nat.add_assoc]; exact (add_mod_eq_of_mod_eq had1).symm)
    have hshift_br : ∀ t, σ (br.val + t) = σ (ar.val + (d₁ + t)) := by
      intro t
      refine hσ_mod _ _ ?_
      have h1 : (br.val + t) % q = (b.val + (r + t)) % q := by
        simp [br, Nat.add_assoc]
      have h2 : (ar.val + (d₁ + t)) % q = ((a.val + d₁) + (r + t)) % q := by
        simp [ar, show a.val + r + (d₁ + t) = (a.val + d₁) + (r + t) by omega]
      rw [h1, h2]
      exact (add_mod_eq_of_mod_eq had1).symm
    have hmatch_b : ∀ j < m - d₁, σ (b.val + j) = σ (br.val + j) := fun j hj ↦ by
      rw [hshift_b j, hshift_br j]
      exact hsp_a.2.1 (d₁ + j) (by omega)
    have hdiff_b : rank (σ (b.val + (m - d₁))) < rank (σ (br.val + (m - d₁))) := by
      rw [hshift_b (m - d₁), hshift_br (m - d₁), show d₁ + (m - d₁) = m by omega]
      exact hlt_a
    have hsp_b := rotLcp_spec (hdiff_fin b br hbr_ne.symm)
    have hmb : rotLcp σ q b.val br.val = m - d₁ := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have heq := hsp_b.2.1 (m - d₁) hgt
        rw [heq] at hdiff_b
        exact lt_irrefl _ hdiff_b
      · exact le_rotLcp (by have := hsp_a.1; omega) hmatch_b
    have hlt_b : ltRot b br := ⟨hbr_ne.symm, by rw [hmb]; exact hdiff_b⟩
    exact hlt_irrefl b (hlt_trans b br b hlt_b (hb_max br hbr_ne))
  -- Claim 2: symmetrically, for all `0 < r < q`, `rotLcp σ q b (b + r) < d₂`
  have hclaim2 : ∀ r, 0 < r → r < q → rotLcp σ q b.val (b.val + r) < d₂ := by
    intro r hr0 hrq
    set ar : Fin q := ⟨(a.val + r) % q, Nat.mod_lt _ hq_pos⟩
    set br : Fin q := ⟨(b.val + r) % q, Nat.mod_lt _ hq_pos⟩
    have har_ne : ar ≠ a := shift_ne a r hr0 hrq
    have hbr_ne : br ≠ b := shift_ne b r hr0 hrq
    rw [lcp_mod_right b r]
    change rotLcp σ q b.val br.val < d₂
    set m := rotLcp σ q b.val br.val with hm_def
    have hlt_b : rank (σ (br.val + m)) < rank (σ (b.val + m)) := by
      have := (hb_max br hbr_ne).2
      rwa [hrotLcp_symm br.val b.val, ← hm_def] at this
    have hsp_b := rotLcp_spec (hdiff_fin b br hbr_ne.symm)
    rw [← hm_def] at hsp_b
    by_contra hge
    push Not at hge
    have hshift_a : ∀ t, σ (a.val + t) = σ (b.val + (d₂ + t)) := fun t ↦
      hσ_mod _ _ (by rw [← Nat.add_assoc]; exact (add_mod_eq_of_mod_eq hbd2).symm)
    have hshift_ar : ∀ t, σ (ar.val + t) = σ (br.val + (d₂ + t)) := by
      intro t
      refine hσ_mod _ _ ?_
      have h1 : (ar.val + t) % q = (a.val + (r + t)) % q := by
        simp [ar, Nat.add_assoc]
      have h2 : (br.val + (d₂ + t)) % q = ((b.val + d₂) + (r + t)) % q := by
        simp [br, show b.val + r + (d₂ + t) = (b.val + d₂) + (r + t) by omega]
      rw [h1, h2]
      exact (add_mod_eq_of_mod_eq hbd2).symm
    have hmatch_a : ∀ j < m - d₂, σ (a.val + j) = σ (ar.val + j) := fun j hj ↦ by
      rw [hshift_a j, hshift_ar j]
      exact hsp_b.2.1 (d₂ + j) (by omega)
    have hdiff_a : rank (σ (ar.val + (m - d₂))) < rank (σ (a.val + (m - d₂))) := by
      rw [hshift_a (m - d₂), hshift_ar (m - d₂), show d₂ + (m - d₂) = m by omega]
      exact hlt_b
    have hsp_a := rotLcp_spec (hdiff_fin a ar har_ne.symm)
    have hma : rotLcp σ q a.val ar.val = m - d₂ := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have heq := hsp_a.2.1 (m - d₂) hgt
        rw [heq] at hdiff_a
        exact lt_irrefl _ hdiff_a
      · exact le_rotLcp (by have := hsp_b.1; omega) hmatch_a
    have hlt_ar : ltRot ar a := ⟨har_ne, by rw [hrotLcp_symm, hma]; exact hdiff_a⟩
    exact hlt_irrefl a (hlt_trans a ar a (ha_min ar har_ne) hlt_ar)
  by_cases hd : d₁ ≤ d₂
  · refine ⟨a.val, a.isLt, fun r hr0 hrq ↦ ?_⟩
    have := hclaim1 r hr0 hrq
    omega
  · refine ⟨b.val, b.isLt, fun r hr0 hrq ↦ ?_⟩
    have := hclaim2 r hr0 hrq
    omega

/-- **Overlap Rotation Lemma** (Breslauer, Jiang, Jiang 1997; `lm:overlap rotation lemma`,
`main.tex` lines 372–377), integer form:
for every periodic semi-infinite string `σ`, there exists a rotation index `k < period(σ)` such
that for every finite nonempty string `s` inequivalent to `σ`,
`2 * ov(s, σ[k]) ≤ 2 * period(s) + period(σ)`. -/
theorem overlap_rotation_lemma_nat [DecidableEq α] {σ : ℕ → α} (h : IsPeriodicSemiInf σ) :
    ∃ k < semiInfPeriod σ h, ∀ s : List α, s ≠ [] →
      ¬ StringSemiInfEquiv s σ h →
      2 * ovSemiInf s (rotateSemiInf σ k) ≤ 2 * period s + semiInfPeriod σ h := by
  set q := semiInfPeriod σ h with hq_def
  have hq_pos : 0 < q := semiInfPeriod_pos σ h
  have hσ_mod : ∀ x y, x % q = y % q → σ x = σ y :=
    fun x y hxy ↦ semiInf_eq_of_mod_eq h hxy
  have not_dvd : ∀ (k : ℕ) (s : List α), s ≠ [] → ¬ StringSemiInfEquiv s σ h →
      period s ≤ ovSemiInf s (rotateSemiInf σ k) → ¬ q ∣ period s := by
    intro k s hs hineq hge hdvd
    set ovL := ovSemiInf s (rotateSemiInf σ k)
    set v := (List.range ovL).map (rotateSemiInf σ k)
    have hv_len : v.length = ovL := by simp [v]
    have hv_eq : s.drop (s.length - ovL) = v := drop_eq_prefix_ovSemiInf s (rotateSemiInf σ k)
    have hv_suf : v <:+ s := ⟨s.take (s.length - ovL), by rw [← hv_eq, List.take_append_drop]⟩
    have hv_q : HasPeriod v q := hasPeriod_mk hq_pos fun i hi ↦ by
      rw [hv_len] at hi
      simp only [v, List.getElem?_map, List.getElem?_range (show i < ovL by omega),
        List.getElem?_range hi, Option.map_some]
      congr 1
      unfold rotateSemiInf
      exact (hσ_mod _ _ (by
        rw [show i + q + k = (i + k) + q by omega, Nat.add_mod_right])).symm
    have hs_q : HasPeriod s q :=
      hasPeriod_of_suffix (hasPeriod_period hs) hv_suf (by omega) hv_q hdvd
    have hp_le_q : period s ≤ q :=
      period_le_of_hasPeriod hs_q
        (le_trans (Nat.le_of_dvd (period_pos hs) hdvd) (period_le_length s))
    have hq_le_p : q ≤ period s := Nat.le_of_dvd (period_pos hs) hdvd
    have hpq : period s = q := le_antisymm hp_le_q hq_le_p
    have hsub : v.take q = (s.drop (s.length - ovL)).take (period s) := by
      rw [hv_eq, hpq]
    have hshift1 : IsCyclicShift (factor s) (v.take q) := by
      rw [hsub]
      exact isCyclicShift_factor_of_sub_length hs
        (by have := ovSemiInf_le_length s (rotateSemiInf σ k); omega)
    have hv_take : v.take q = semiInfFactor (rotateSemiInf σ k) (isPeriodicSemiInf_rotate h k) := by
      apply List.ext_getElem
      · rw [List.length_take, hv_len, semiInfFactor_length, semiInfPeriod_rotate]
        exact Nat.min_eq_left (by omega)
      · intro i hi1 hi2
        rw [List.getElem_take]
        simp only [v, semiInfFactor, List.getElem_map, List.getElem_range]
    rw [hv_take, semiInfFactor_rotate σ h k] at hshift1
    exact hineq (isCyclicShift_trans hshift1 (isCyclicShift_symm (isCyclicShift_rotate _ k)))
  by_cases hq1 : q = 1
  · refine ⟨0, by omega, fun s hs hineq ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hge : period s ≤ ovSemiInf s (rotateSemiInf σ 0) := by omega
    exact not_dvd 0 s hs hineq hge (by rw [hq1]; exact one_dvd _)
  · obtain ⟨k, hk, hlcp⟩ := exists_good_rotation_lcp h (by omega)
    refine ⟨k, hk, fun s hs hineq ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    set ovL := ovSemiInf s (rotateSemiInf σ k)
    set p := period s
    have hge : p ≤ ovL := by omega
    have hndvd : ¬ q ∣ p := not_dvd k s hs hineq hge
    set r := p % q
    have hr0 : 0 < r := Nat.pos_of_ne_zero (fun hr ↦ hndvd (Nat.dvd_of_mod_eq_zero hr))
    have hrq : r < q := Nat.mod_lt p hq_pos
    have hbound : 2 * rotLcp σ q k (k + r) ≤ q := hlcp r hr0 hrq
    set v := (List.range ovL).map (rotateSemiInf σ k)
    have hv_eq : s.drop (s.length - ovL) = v := drop_eq_prefix_ovSemiInf s (rotateSemiInf σ k)
    have hv_suf : v <:+ s := ⟨s.take (s.length - ovL), by rw [← hv_eq, List.take_append_drop]⟩
    have hv_p : HasPeriod v p := hasPeriod_of_infix (hasPeriod_period hs) hv_suf.isInfix
    have hmatch : ∀ i < min (ovL - p) q, σ (k + i) = σ (k + r + i) := by
      intro i hi
      have hi1 : i + p < ovL := by omega
      have hget := hv_p.getElem?_eq (i := i)
        (by simp only [v, List.length_map, List.length_range]; exact hi1)
      simp only [v, List.getElem?_map, List.getElem?_range (show i < ovL by omega),
        List.getElem?_range hi1, Option.map_some, Option.some.injEq] at hget
      unfold rotateSemiInf at hget
      have h1 : σ (k + i) = σ (i + k) := by rw [Nat.add_comm]
      have h2 : σ (i + p + k) = σ (k + r + i) :=
        hσ_mod _ _ (by
          rw [show i + p + k = (k + i) + p by omega, show k + r + i = (k + i) + r by omega,
            Nat.add_mod (k + i) p, Nat.add_mod (k + i) r, Nat.mod_mod])
      exact h1.trans (hget.trans h2)
    have hle : min (ovL - p) q ≤ rotLcp σ q k (k + r) :=
      le_rotLcp (min_le_right (ovL - p) q) hmatch
    omega

/-- **Overlap Rotation Lemma** (Breslauer, Jiang, Jiang 1997; `lm:overlap rotation lemma`,
`main.tex` lines 372–377):
for every periodic semi-infinite string `σ`, there exists `k` such that for every finite nonempty
string `s` inequivalent to `σ`, `ov(s, σ[k]) ≤ period(s) + (1 / 2) * period(σ)`. -/
theorem overlap_rotation_lemma [DecidableEq α] {σ : ℕ → α} (h : IsPeriodicSemiInf σ) :
    ∃ k < semiInfPeriod σ h, ∀ s : List α, s ≠ [] →
      ¬ StringSemiInfEquiv s σ h →
      (ovSemiInf s (rotateSemiInf σ k) : ℝ) ≤
        (period s : ℝ) + (1 / 2 : ℝ) * (semiInfPeriod σ h : ℝ) := by
  obtain ⟨k, hk, hbound⟩ := overlap_rotation_lemma_nat h
  refine ⟨k, hk, fun s hs hineq ↦ ?_⟩
  have hn : (2 * ovSemiInf s (rotateSemiInf σ k) : ℝ) ≤
      (2 * period s + semiInfPeriod σ h : ℝ) := by
    exact_mod_cast hbound s hs hineq
  linarith

end SemiInfinite

end

end Papers.arxiv_2601_15814
