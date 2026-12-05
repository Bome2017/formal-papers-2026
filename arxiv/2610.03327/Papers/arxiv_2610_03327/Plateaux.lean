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

public import Papers.arxiv_2610_03327.SymbolicAdjustments
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice

import Mathlib.Data.Set.Countable
import Mathlib.Tactic.FinCases

/-!
# Symbolic Right-Boundary Plateaux for Decreasing Lorenz Shift Spaces

This module develops, in Lean with standard axioms, the structure theory of symbolic
right-boundary plateaux $P(b) = \{\varepsilon \in 2\{1, 2\}^{\mathbb{N}} :
\Omega(a, \varepsilon) = \Omega(a, b)\}$ for decreasing Lorenz shift spaces $\Omega(a, b)$,
covering order-convexity, boundary uniqueness, boundary-return times, finite-return plateaux
$(L, b]$ with countable survivor-space symmetric difference, non-self-admissible plateaux at
$a = \ell_0$, singleton plateaux, and periodic/preperiodic examples.

## Main declarations
* `Papers.arxiv_2610_03327.symPlateau`, `mem_symPlateau_of_altLe`,
  `eq_of_isSelfAdmissibleRight_of_omegaSpace_eq`.
* `Papers.arxiv_2610_03327.evenSelfReturn`, `oddLeftArrival`, `plateauReturnTime`,
  `plateauLeftEndpoint`, `symPlateau_of_plateauReturnTime_eq_natCast`,
  `countable_symmDiff_omegaSpace_plateauLeftEndpoint`.
* `Papers.arxiv_2610_03327.symPlateau_ellZero_of_min_even`, `symPlateau_ellZero_of_min_odd`,
  `symPlateau_eq_singleton_iff_plateauReturnTime_eq_top`, `symPlateau_structure`.
* `Papers.arxiv_2610_03327.exTwoReturnPlateaux`, `exSingletonSurvivorPlateau`.

## Source correspondence
* `revised.tex` (`arXiv:2610.03327`), Section 1 and Section 4.2.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2610_03327
open Set SymbolicDynamics.FullShift

/-! ### 1. Symbolic right-boundary plateaux, order-convexity, and boundary uniqueness -/

/-- Symbolic right-boundary plateau $P(b) = \{\varepsilon \in 2\{1, 2\}^{\mathbb{N}} :
\Omega(a, \varepsilon) = \Omega(a, b)\}$ for fixed left boundary `a`. -/
def symPlateau (a b : ℕ → Sym) : Set (ℕ → Sym) :=
  {ε | ε 0 = .two ∧ omegaSpace a ε = omegaSpace a b}
theorem symPlateau_def (a b : ℕ → Sym) :
    symPlateau a b = {ε | ε 0 = .two ∧ omegaSpace a ε = omegaSpace a b} := by rfl
@[simp, grind =] theorem mem_symPlateau_iff {a b ε : ℕ → Sym} :
    ε ∈ symPlateau a b ↔ ε 0 = .two ∧ omegaSpace a ε = omegaSpace a b := Iff.rfl
/-- Every sequence `b` beginning with `.two` belongs to `symPlateau a b`. -/
theorem self_mem_symPlateau {a b : ℕ → Sym} (hb0 : b 0 = .two) : b ∈ symPlateau a b := ⟨hb0, rfl⟩

private theorem shift_ge_eq {k m : ℕ} (h : k ≤ m) (u : ℕ → Sym) :
    shift m u = shift (m - k) (shift k u) := by conv_lhs => rw [← Nat.add_sub_of_le h, shift_add]
private theorem not_inAltIoo_zero_of_mem_omegaSpace {a b w : ℕ → Sym} (hw : w ∈ omegaSpace a b) :
    ¬ (altLt a w ∧ altLt w b) := by simpa using hw 0
private theorem head_two_of_altLe {u v : ℕ → Sym} (hu : u 0 = .two) (hle : altLe u v) :
    v 0 = .two := (Sym.eq_one_or_eq_two (v 0)).elim
  (fun hv1 ↦ (not_altLt_iff_altLe.mpr hle (altLt_of_head_one_two hv1 hu)).elim) id
private theorem set_head_two_and_eq {P : (ℕ → Sym) → Prop} (h : ∀ ε, P ε → ε 0 = .two) :
    {ε | ε 0 = .two ∧ P ε} = {ε | P ε} := ext fun ε ↦ ⟨fun hε ↦ hε.2, fun hε ↦ ⟨h ε hε, hε⟩⟩
private theorem altLe_of_mem_omegaSpace_of_head_two {a b w : ℕ → Sym}
    (ha0 : a 0 = .one) (hw0 : w 0 = .two) (hw : w ∈ omegaSpace a b) : altLe b w :=
  not_altLt_iff_altLe.mp fun hlt ↦
    not_inAltIoo_zero_of_mem_omegaSpace hw ⟨altLt_of_head_one_two ha0 hw0, hlt⟩
private theorem altLe_of_mem_omegaSpace_of_head_one {a b w : ℕ → Sym}
    (hb0 : b 0 = .two) (hw0 : w 0 = .one) (hw : w ∈ omegaSpace a b) : altLe w a :=
  not_altLt_iff_altLe.mp fun hlt ↦
    not_inAltIoo_zero_of_mem_omegaSpace hw ⟨hlt, altLt_of_head_one_two hw0 hb0⟩
private theorem ellZero_mem_omegaSpace (b : ℕ → Sym) : ellZero ∈ omegaSpace ellZero b := by
  rintro (_ | d) ⟨h1, h2⟩
  · exact altLt_irrefl ellZero (by simpa using h1)
  · rw [ellZero_def, shift_succ_consSym] at h1 h2
    exact (shift_eZero_eq_or d).elim
      (fun he0 ↦ not_altLt_iff_altLe.mpr (altLe_ellZero_of_head_one eZero_zero) (he0 ▸ h1))
      fun he1 ↦ not_altLt_eOne b (he1 ▸ h2)

/-- `symPlateau a b` is order-convex with respect to `altLe`. -/
theorem mem_symPlateau_of_altLe {a b ε₁ ε ε₂ : ℕ → Sym} (h₁ : altLe ε₁ ε) (h₂ : altLe ε ε₂)
    (hε₁ : ε₁ ∈ symPlateau a b) (hε₂ : ε₂ ∈ symPlateau a b) : ε ∈ symPlateau a b :=
  ⟨head_two_of_altLe hε₁.1 h₁, Subset.antisymm
    (hε₁.2 ▸ omegaSpace_anti_left_mono_right (altLe_refl a) h₁)
    (hε₂.2 ▸ omegaSpace_anti_left_mono_right (altLe_refl a) h₂)⟩
/-- For fixed `a` (`a 0 = .one`), a surviving right boundary (`b 0 = .two`) is uniquely determined
by `omegaSpace a b`. -/
theorem eq_of_mem_omegaSpace_right_of_omegaSpace_eq {a b₁ b₂ : ℕ → Sym}
    (ha0 : a 0 = .one) (hb₁0 : b₁ 0 = .two) (hb₂0 : b₂ 0 = .two)
    (hb₁ : b₁ ∈ omegaSpace a b₁) (hb₂ : b₂ ∈ omegaSpace a b₂)
    (heq : omegaSpace a b₁ = omegaSpace a b₂) : b₁ = b₂ :=
  altLe_antisymm (altLe_of_mem_omegaSpace_of_head_two ha0 hb₂0 (heq ▸ hb₂))
    (altLe_of_mem_omegaSpace_of_head_two ha0 hb₁0 (heq.symm ▸ hb₁))
/-- A right self-admissible sequence is uniquely determined by its survivor space at `ellZero`. -/
theorem eq_of_isSelfAdmissibleRight_of_omegaSpace_eq {b₁ b₂ : ℕ → Sym}
    (hb₁ : IsSelfAdmissibleRight b₁) (hb₂ : IsSelfAdmissibleRight b₂)
    (heq : omegaSpace ellZero b₁ = omegaSpace ellZero b₂) : b₁ = b₂ :=
  eq_of_mem_omegaSpace_right_of_omegaSpace_eq ellZero_zero hb₁.1 hb₂.1 hb₁.2 hb₂.2 heq

/-! ### 2. Nonperiodicity and shift-preimage difference helpers -/

/-- Any sequence of the form `prependWord p ellZero` has no positive period. -/
theorem shift_prependWord_ellZero_ne_self {r : ℕ} (p : Fin r → Sym) {q : ℕ} (hq : 1 ≤ q) :
    shift q (prependWord p ellZero) ≠ prependWord p ellZero := by
  intro hper; let k := q - 1; have hqk : q = k + 1 := (Nat.sub_add_cancel hq).symm
  have h1 := congr_fun hper r; have h2 := congr_fun hper (r + 1)
  rw [shift_apply, hqk, show k + 1 + r = r + (k + 1) by omega, prependWord_add,
    prependWord_ge _ _ (le_refl r), Nat.sub_self, ellZero_def, consSym_succ, consSym_zero] at h1
  rw [shift_apply, hqk, show k + 1 + (r + 1) = r + (k + 2) by omega, prependWord_add,
    prependWord_add, ellZero_def, consSym_succ, consSym_succ, eZero_zero] at h2
  exact (Nat.even_or_odd k).elim (fun hek ↦ by rw [eZero_of_odd hek.add_one] at h2; cases h2)
    fun hok ↦ by rw [eZero_of_odd hok] at h1; cases h1
private theorem shift_ellZero_ne_self {q : ℕ} (hq : 1 ≤ q) : shift q ellZero ≠ ellZero := by
  simpa using shift_prependWord_ellZero_ne_self (![] : Fin 0 → Sym) hq
/-- `rZero = 2(21)^∞` has no positive period. -/
theorem shift_rZero_ne_self {q : ℕ} (hq : 1 ≤ q) : shift q rZero ≠ rZero := by
  intro hper; let k := q - 1; have hqk : q = k + 1 := (Nat.sub_add_cancel hq).symm
  have h1 : eOne k = .two := by simpa [rZero_def, hqk] using congr_fun hper 0
  have h2 : eOne (k + 1) = .two := by simpa [rZero_def, hqk, Nat.add_assoc] using congr_fun hper 1
  exact (Nat.even_or_odd k).elim (fun hek ↦ by rw [eOne_of_odd hek.add_one] at h2; cases h2)
    fun hok ↦ by rw [eOne_of_odd hok] at h1; cases h1

private theorem exists_shift_eq_of_even_return {a B ω : ℕ → Sym} {n : ℕ}
    (hn : 1 ≤ n) (heven : Even n) (hB_per : shift n B = B)
    (hωL : ω ∈ omegaSpace a (prependWord (prefixWord B n) a)) (hωB : ω ∉ omegaSpace a B) :
    ∃ r : ℕ, shift r ω = prependWord (prefixWord B n) a := by
  set w := prefixWord B n; set L := prependWord w a
  have hpL : prefixWord L n = w := prefixWord_prependWord w a
  rw [mem_omegaSpace_iff] at hωB; push Not at hωB; obtain ⟨r, hra, hrb⟩ := hωB
  by_contra hno; push Not at hno; set u₀ := shift r ω
  have hu₀L : u₀ ∈ omegaSpace a L := mapsTo_shift_omegaSpace a L r hωL
  have hiter : ∀ j : ℕ, altLe L (shift (j * n) u₀) ∧ altLt (shift (j * n) u₀) B := fun j ↦ by
    induction j with
    | zero => simpa using ⟨not_altLt_iff_altLe.mp fun hlt ↦ hωL r ⟨hra, hlt⟩, hrb⟩
    | succ j ih =>
      set v := shift (j * n) u₀
      have hv_mem : v ∈ omegaSpace a L := mapsTo_shift_omegaSpace a L (j * n) hu₀L
      have hLv_lt : altLt L v := altLt_iff_altLe_and_ne.mpr
        ⟨ih.1, fun hv ↦ hno (r + j * n) ((shift_add r (j * n) ω).trans hv.symm)⟩
      have hpv := (prefixWord_eq_of_altLe_of_prefixWord_eq ih.1 (altLe_of_altLt ih.2) hpL).trans hpL
      have hv_eq : prependWord w (shift n v) = v := by rw [← hpv, prependWord_prefixWord_shift]
      have hB_eq : prependWord w B = B := by
        conv_lhs => rw [← hB_per]; exact prependWord_prefixWord_shift B n
      have ha_nv := (altLt_prependWord_iff_of_even heven w a (shift n v)).mp (hv_eq.symm ▸ hLv_lt)
      have hnv_B := (altLt_prependWord_iff_of_even heven w (shift n v) B).mp
        (by rw [hv_eq, hB_eq]; exact ih.2)
      rw [Nat.succ_mul, shift_add]
      exact ⟨not_altLt_iff_altLe.mp fun hlt ↦ hv_mem n ⟨ha_nv, hlt⟩, hnv_B⟩
  have heq : u₀ = B := funext fun m ↦ by
    have hj := hiter (m / n)
    have hp := (prefixWord_eq_of_altLe_of_prefixWord_eq hj.1 (altLe_of_altLt hj.2) hpL).trans hpL
    have hval := prefixWord_eq_iff.mp hp (m % n) (Nat.mod_lt m hn)
    have hBm : B m = B (m % n) := by
      simpa [shift_apply] using congr_fun (shift_mod_of_shift_eq hB_per m) 0
    rw [shift_apply, mul_comm, Nat.div_add_mod] at hval; exact hval.trans hBm.symm
  exact altLt_irrefl B (heq ▸ hrb)
private theorem exists_shift_eq_of_odd_return {a B ω : ℕ → Sym} {n : ℕ}
    (hodd : Odd n) (hB_ret : shift n B = a)
    (hωL : ω ∈ omegaSpace a (periodizeSeq B n)) (hωB : ω ∉ omegaSpace a B) :
    ∃ r : ℕ, shift r ω = periodizeSeq B n := by
  set w := prefixWord B n; set L := periodizeSeq B n
  have hpL : prefixWord L n = w := prefixWord_periodizeSeq B n
  rw [mem_omegaSpace_iff] at hωB; push Not at hωB; obtain ⟨r, hra, hrb⟩ := hωB
  by_contra hno; push Not at hno; set u₀ := shift r ω
  have hLu₀ : altLe L u₀ := not_altLt_iff_altLe.mp fun hlt ↦ hωL r ⟨hra, hlt⟩
  have hpu₀ := (prefixWord_eq_of_altLe_of_prefixWord_eq hLu₀ (altLe_of_altLt hrb) hpL).trans hpL
  have hu₀_eq : prependWord w (shift n u₀) = u₀ := by rw [← hpu₀, prependWord_prefixWord_shift]
  have hB_eq : prependWord w a = B := by rw [← hB_ret, prependWord_prefixWord_shift]
  exact mapsTo_shift_omegaSpace a L r hωL n
    ⟨(altLt_prependWord_iff_of_odd hodd w (shift n u₀) a).mp (by rwa [hu₀_eq, hB_eq]),
      (altLt_prependWord_iff_of_odd hodd w L (shift n u₀)).mp
        (by rw [← periodizeSeq_eq_prependWord B n, hu₀_eq]
            exact altLt_iff_altLe_and_ne.mpr ⟨hLu₀, (hno r).symm⟩)⟩
private theorem omegaSpace_eq_of_sdiff_preimages {a L B ε : ℕ → Sym}
    (haL : altLt a L) (hLε : altLt L ε) (hεB : altLe ε B)
    (hsdiff : ∀ ω, ω ∈ omegaSpace a L → ω ∉ omegaSpace a B → ∃ r : ℕ, shift r ω = L) :
    omegaSpace a ε = omegaSpace a B :=
  Subset.antisymm (fun ω hωε ↦ by
    by_contra hωB; obtain ⟨r, hr⟩ := hsdiff ω
      (omegaSpace_anti_left_mono_right (altLe_refl a) (altLe_of_altLt hLε) hωε) hωB
    exact hωε r (hr ▸ ⟨haL, hLε⟩)) (omegaSpace_anti_left_mono_right (altLe_refl a) hεB)

/-! ### 3. Boundary-return times and boundary-return plateaux for weak-admissible pairs -/

/-- Least positive even self-return time $\min\{2j : j \ge 1,\ \sigma^{2j}(b) = b\}$ in `ℕ∞`. -/
noncomputable def evenSelfReturn (b : ℕ → Sym) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ j ≥ 1, k = (2 * j : ℕ) ∧ shift (2 * j) b = b}
theorem evenSelfReturn_def (b : ℕ → Sym) :
    evenSelfReturn b = sInf {k : ℕ∞ | ∃ j ≥ 1, k = (2 * j : ℕ) ∧ shift (2 * j) b = b} := by rfl
/-- Least odd arrival time $\min\{2j + 1 : j \ge 0,\ \sigma^{2j + 1}(b) = a\}$ at `a` in `ℕ∞`. -/
noncomputable def oddLeftArrival (a b : ℕ → Sym) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ j : ℕ, k = (2 * j + 1 : ℕ) ∧ shift (2 * j + 1) b = a}
theorem oddLeftArrival_def (a b : ℕ → Sym) : oddLeftArrival a b =
    sInf {k : ℕ∞ | ∃ j : ℕ, k = (2 * j + 1 : ℕ) ∧ shift (2 * j + 1) b = a} := by rfl
/-- Combined boundary-return time `min (evenSelfReturn b) (oddLeftArrival a b)` in `ℕ∞`. -/
noncomputable def plateauReturnTime (a b : ℕ → Sym) : ℕ∞ :=
  min (evenSelfReturn b) (oddLeftArrival a b)
theorem plateauReturnTime_def (a b : ℕ → Sym) :
    plateauReturnTime a b = min (evenSelfReturn b) (oddLeftArrival a b) := by rfl
/-- Left endpoint sequence `L` of a finite-return plateau: `(b|_k) a` when `k` is even, and
`(b|_k)^∞` when `k` is odd. -/
def plateauLeftEndpoint (a b : ℕ → Sym) (k : ℕ) : ℕ → Sym :=
  if Even k then prependWord (prefixWord b k) a else periodizeSeq b k
theorem plateauLeftEndpoint_def (a b : ℕ → Sym) (k : ℕ) : plateauLeftEndpoint a b k =
    if Even k then prependWord (prefixWord b k) a else periodizeSeq b k := by rfl
theorem plateauLeftEndpoint_of_even (a b : ℕ → Sym) {k : ℕ} (hk : Even k) :
    plateauLeftEndpoint a b k = prependWord (prefixWord b k) a := ite_eq_left hk
theorem plateauLeftEndpoint_of_odd (a b : ℕ → Sym) {k : ℕ} (hk : Odd k) :
    plateauLeftEndpoint a b k = periodizeSeq b k := ite_eq_right (Nat.not_even_iff_odd.mpr hk)

private theorem sInf_natCast_eq_top_iff {P : ℕ → Prop} :
    sInf {x : ℕ∞ | ∃ m : ℕ, x = (m : ℕ∞) ∧ P m} = ⊤ ↔ ∀ m : ℕ, ¬ P m :=
  (sInf_eq_top).trans ⟨fun h m hm ↦ ENat.natCast_ne_top m (h (m : ℕ∞) ⟨m, rfl, hm⟩),
    fun h _ ⟨m, _, hm⟩ ↦ (h m hm).elim⟩
private theorem sInf_natCast_eq_natCast_iff {P : ℕ → Prop} {k : ℕ} :
    sInf {x : ℕ∞ | ∃ m : ℕ, x = (m : ℕ∞) ∧ P m} = (k : ℕ∞) ↔ P k ∧ ∀ m < k, ¬ P m := by
  classical
  refine ⟨fun hs ↦ ?_, fun ⟨hpk, hmin⟩ ↦ le_antisymm (sInf_le ⟨k, rfl, hpk⟩)
    (le_sInf fun x ⟨m, hx, hm⟩ ↦ hx ▸ Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin m hlt hm))⟩
  have hex : ∃ m : ℕ, P m := by
    by_contra hno; push Not at hno
    exact ENat.natCast_ne_top k (hs.symm.trans (sInf_natCast_eq_top_iff.mpr hno))
  have hs_eq : sInf {x : ℕ∞ | ∃ m : ℕ, x = (m : ℕ∞) ∧ P m} = (Nat.find hex : ℕ∞) :=
    le_antisymm (sInf_le ⟨_, rfl, Nat.find_spec hex⟩) (le_sInf fun _ ⟨m, hx, hm⟩ ↦
      hx ▸ Nat.cast_le.mpr (not_lt.mp fun hlt ↦ Nat.find_min hex hlt hm))
  obtain rfl : k = Nat.find hex := Nat.cast_injective (hs.symm.trans hs_eq)
  exact ⟨Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
private theorem evenSelfReturn_set_eq (b : ℕ → Sym) :
    {k : ℕ∞ | ∃ j ≥ 1, k = (2 * j : ℕ) ∧ shift (2 * j) b = b} =
      {x : ℕ∞ | ∃ m : ℕ, x = (m : ℕ∞) ∧ 1 ≤ m ∧ Even m ∧ shift m b = b} := by
  ext x; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨j, hj1, hx, hsh⟩ ↦ ⟨2 * j, hx, by omega, even_two_mul j, hsh⟩,
    fun ⟨m, hx, hm1, ⟨j, hmj⟩, hsh⟩ ↦
      ⟨j, by omega, hx.trans (by congr 1; omega), by rwa [show 2 * j = m by omega]⟩⟩
private theorem oddLeftArrival_set_eq (a b : ℕ → Sym) :
    {k : ℕ∞ | ∃ j : ℕ, k = (2 * j + 1 : ℕ) ∧ shift (2 * j + 1) b = a} =
      {x : ℕ∞ | ∃ m : ℕ, x = (m : ℕ∞) ∧ 1 ≤ m ∧ Odd m ∧ shift m b = a} := by
  ext x; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨j, hx, hsh⟩ ↦ ⟨2 * j + 1, hx, by omega, ⟨j, rfl⟩, hsh⟩,
    fun ⟨m, hx, _, ⟨j, hmj⟩, hsh⟩ ↦ ⟨j, hmj ▸ hx, hmj ▸ hsh⟩⟩
private theorem plateauReturnTime_eq_sInf (a b : ℕ → Sym) :
    plateauReturnTime a b = sInf {x : ℕ∞ | ∃ m : ℕ, x = (m : ℕ∞) ∧
      1 ≤ m ∧ ((Even m ∧ shift m b = b) ∨ (Odd m ∧ shift m b = a))} := by
  rw [plateauReturnTime_def, evenSelfReturn_def, oddLeftArrival_def,
    evenSelfReturn_set_eq, oddLeftArrival_set_eq, ← sInf_union]
  congr 1; ext x; simp only [mem_union, mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨m, hx, hm1, he, hs⟩ ↦ ⟨m, hx, hm1, Or.inl ⟨he, hs⟩⟩)
      (fun ⟨m, hx, hm1, ho, hs⟩ ↦ ⟨m, hx, hm1, Or.inr ⟨ho, hs⟩⟩),
    fun ⟨m, hx, hm1, h⟩ ↦ h.elim (fun ⟨he, hs⟩ ↦ Or.inl ⟨m, hx, hm1, he, hs⟩)
      (fun ⟨ho, hs⟩ ↦ Or.inr ⟨m, hx, hm1, ho, hs⟩)⟩

/-- `evenSelfReturn b = (k : ℕ∞)` iff `k ≥ 1` is the least positive even period of `b`. -/
theorem evenSelfReturn_eq_natCast_iff {b : ℕ → Sym} {k : ℕ} :
    evenSelfReturn b = (k : ℕ∞) ↔
      1 ≤ k ∧ Even k ∧ shift k b = b ∧ ∀ r : ℕ, 1 ≤ r → r < k → Even r → shift r b ≠ b := by
  rw [evenSelfReturn_def, evenSelfReturn_set_eq, sInf_natCast_eq_natCast_iff]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, hm⟩ ↦ ⟨h1, h2, h3, fun r hr1 hrk hre hrs ↦ hm r hrk ⟨hr1, hre, hrs⟩⟩,
    fun ⟨h1, h2, h3, hm⟩ ↦ ⟨⟨h1, h2, h3⟩, fun r hrk ⟨hr1, hre, hrs⟩ ↦ hm r hr1 hrk hre hrs⟩⟩
/-- `evenSelfReturn b = ⊤` iff `b` has no positive even period. -/
theorem evenSelfReturn_eq_top_iff {b : ℕ → Sym} :
    evenSelfReturn b = ⊤ ↔ ∀ r : ℕ, 1 ≤ r → Even r → shift r b ≠ b := by
  rw [evenSelfReturn_def, evenSelfReturn_set_eq, sInf_natCast_eq_top_iff]
  exact ⟨fun h r hr1 hre hrs ↦ h r ⟨hr1, hre, hrs⟩, fun h r ⟨hr1, hre, hrs⟩ ↦ h r hr1 hre hrs⟩
/-- `oddLeftArrival a b = (k : ℕ∞)` iff `k` is the least odd shift time with `shift k b = a`. -/
theorem oddLeftArrival_eq_natCast_iff {a b : ℕ → Sym} {k : ℕ} :
    oddLeftArrival a b = (k : ℕ∞) ↔
      Odd k ∧ shift k b = a ∧ ∀ r : ℕ, r < k → Odd r → shift r b ≠ a := by
  rw [oddLeftArrival_def, oddLeftArrival_set_eq, sInf_natCast_eq_natCast_iff]
  exact ⟨fun ⟨⟨_, hko, hks⟩, hmin⟩ ↦ ⟨hko, hks, fun r hrk hro hrs ↦
      hmin r hrk ⟨by obtain ⟨j, rfl⟩ := hro; omega, hro, hrs⟩⟩,
    fun ⟨hko, hks, hmin⟩ ↦ ⟨⟨by obtain ⟨j, rfl⟩ := hko; omega, hko, hks⟩,
      fun r hrk ⟨_, hro, hrs⟩ ↦ hmin r hrk hro hrs⟩⟩
/-- `oddLeftArrival a b = ⊤` iff no odd shift of `b` equals `a`. -/
theorem oddLeftArrival_eq_top_iff {a b : ℕ → Sym} :
    oddLeftArrival a b = ⊤ ↔ ∀ r : ℕ, Odd r → shift r b ≠ a := by
  rw [oddLeftArrival_def, oddLeftArrival_set_eq, sInf_natCast_eq_top_iff]
  exact ⟨fun h r hro hrs ↦ h r ⟨by obtain ⟨j, rfl⟩ := hro; omega, hro, hrs⟩,
    fun h r ⟨_, hro, hrs⟩ ↦ h r hro hrs⟩
/-- `plateauReturnTime a b = (k : ℕ∞)` iff `k ≥ 1` is the least positive integer satisfying
`(Even k ∧ shift k b = b) ∨ (Odd k ∧ shift k b = a)`. -/
theorem plateauReturnTime_eq_natCast_iff {a b : ℕ → Sym} {k : ℕ} :
    plateauReturnTime a b = (k : ℕ∞) ↔
      1 ≤ k ∧ ((Even k ∧ shift k b = b) ∨ (Odd k ∧ shift k b = a)) ∧
        ∀ r : ℕ, 1 ≤ r → r < k → ¬ ((Even r ∧ shift r b = b) ∨ (Odd r ∧ shift r b = a)) := by
  rw [plateauReturnTime_eq_sInf, sInf_natCast_eq_natCast_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, hm⟩ ↦ ⟨h1, h2, fun r hr1 hrk hr ↦ hm r hrk ⟨hr1, hr⟩⟩,
    fun ⟨h1, h2, hm⟩ ↦ ⟨⟨h1, h2⟩, fun r hrk ⟨hr1, hr⟩ ↦ hm r hr1 hrk hr⟩⟩
/-- `plateauReturnTime a b = ⊤` iff neither an even positive self-return nor an odd arrival at `a`
occurs along the orbit of `b`. -/
theorem plateauReturnTime_eq_top_iff {a b : ℕ → Sym} :
    plateauReturnTime a b = ⊤ ↔
      ∀ r : ℕ, 1 ≤ r → ¬ ((Even r ∧ shift r b = b) ∨ (Odd r ∧ shift r b = a)) := by
  rw [plateauReturnTime_eq_sInf, sInf_natCast_eq_top_iff]
  exact ⟨fun h r hr1 hr ↦ h r ⟨hr1, hr⟩, fun h r ⟨hr1, hr⟩ ↦ h r hr1 hr⟩

private theorem plateauLeftEndpoint_props {a b : ℕ → Sym} {k : ℕ}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b)
    (hk : plateauReturnTime a b = (k : ℕ∞)) :
    let L := plateauLeftEndpoint a b k
    L 0 = .two ∧ altLt a L ∧ altLt L b ∧ L ∈ omegaSpace a L := by
  obtain ⟨hk1, hk_ret, hk_min⟩ := plateauReturnTime_eq_natCast_iff.mp hk
  set w := prefixWord b k; set L := plateauLeftEndpoint a b k
  have hL_pref : prefixWord L k = w := hk_ret.elim
    (fun h ↦ by simp [L, plateauLeftEndpoint_of_even a b h.1, w])
    fun h ↦ by simp [L, plateauLeftEndpoint_of_odd a b h.1, w]
  have hL0 : L 0 = .two := (prefixWord_eq_iff.mp hL_pref 0 hk1).trans hb0
  have haL : altLt a L := altLt_of_head_one_two ha0 hL0
  have hLb : altLt L b := by
    rcases hk_ret with ⟨hek, hkb⟩ | ⟨hok, hka⟩
    · rw [show L = prependWord w a from plateauLeftEndpoint_of_even a b hek]
      conv_rhs => rw [← prependWord_prefixWord_shift b k, hkb]
      exact (altLt_prependWord_iff_of_even hek w a b).mpr (altLt_of_head_one_two ha0 hb0)
    · have hL_eq : L = periodizeSeq b k := plateauLeftEndpoint_of_odd a b hok
      conv_lhs => rw [hL_eq, periodizeSeq_eq_prependWord b k, ← hL_eq]
      conv_rhs => rw [← prependWord_prefixWord_shift b k, hka]
      exact (altLt_prependWord_iff_of_odd hok w L a).mpr haL
  refine ⟨hL0, haL, hLb, fun m ⟨hma, hmL⟩ ↦ ?_⟩
  have hcheck_lt : ∀ j : ℕ, 1 ≤ j → j < k → ¬ (altLt a (shift j L) ∧ altLt (shift j L) L) := by
    intro j hj1 hjk ⟨hja, hjL⟩; set h := k - j; set pbj := prefixWord b j
    have hjh : j + h = k := Nat.add_sub_of_le (le_of_lt hjk)
    have hL_j : L = prependWord pbj (shift j L) := by
      conv_lhs => rw [← prependWord_prefixWord_shift L j]
      congr 1; exact prefixWord_eq_iff.mpr fun i hi ↦ prefixWord_eq_iff.mp hL_pref i (hi.trans hjk)
    have hb_j : prependWord pbj (shift j b) = b := prependWord_prefixWord_shift b j
    have hqj_mem : shift j b ∈ omegaSpace a b := mapsTo_shift_omegaSpace a b j hab.2
    have h_pin : ∀ x ∈ omegaSpace a b,
        altLt L (prependWord pbj x) → altLe (prependWord pbj x) b → x = shift j b := by
      intro x hx hLy hyb; set y := prependWord pbj x
      have hpy :=
        (prefixWord_eq_of_altLe_of_prefixWord_eq (altLe_of_altLt hLy) hyb hL_pref).trans hL_pref
      have hshy : shift k y = shift h x := by rw [← hjh, shift_add, shift_prependWord]
      have hy_eq : prependWord w (shift h x) = y := by
        conv_rhs => rw [← prependWord_prefixWord_shift y k, hpy, hshy]
      have htail : shift h x = shift k b := by
        rcases hk_ret with ⟨hek, hkb⟩ | ⟨hok, hka⟩
        · have hL_eq : L = prependWord w a := plateauLeftEndpoint_of_even a b hek
          have hb_eq : prependWord w b = b := by
            conv_rhs => rw [← prependWord_prefixWord_shift b k, hkb]
          exact hkb.symm ▸ altLe_antisymm
            ((altLe_prependWord_iff_of_even hek w _ b).mp (by rwa [hy_eq, hb_eq]))
            (not_altLt_iff_altLe.mp fun hlt ↦ hx h
              ⟨(altLt_prependWord_iff_of_even hek w a _).mp (by rwa [← hL_eq, hy_eq]), hlt⟩)
        · have hL_eq : L = periodizeSeq b k := plateauLeftEndpoint_of_odd a b hok
          have hL_w : prependWord w L = L := by
            conv_rhs => rw [hL_eq, periodizeSeq_eq_prependWord b k, ← hL_eq]
          have hb_eq : prependWord w a = b := by rw [← hka, prependWord_prefixWord_shift]
          exact hka.symm ▸ altLe_antisymm (not_altLt_iff_altLe.mp fun hlt ↦ hx h ⟨hlt, altLt_trans
              ((altLt_prependWord_iff_of_odd hok w L _).mp (by rwa [hL_w, hy_eq])) hLb⟩)
            ((altLe_prependWord_iff_of_odd hok w _ a).mp (by rwa [hy_eq, hb_eq]))
      simpa [y] using congr_arg (shift j)
        (by rw [← hy_eq, htail, prependWord_prefixWord_shift] : y = b)
    rcases Nat.even_or_odd j with hej | hoj
    · have hjLb := (altLt_prependWord_iff_of_even hej pbj (shift j L) (shift j b)).mp
        (by rwa [← hL_j, hb_j])
      have hb_le_qj : altLe b (shift j b) := not_altLt_iff_altLe.mp fun hlt ↦
        not_inAltIoo_zero_of_mem_omegaSpace hqj_mem ⟨altLt_trans hja hjLb, hlt⟩
      exact hk_min j hj1 hjk (Or.inl ⟨hej, (h_pin b hab.2
        (by rw [hL_j]; exact (altLt_prependWord_iff_of_even hej pbj _ b).mpr (altLt_trans hjL hLb))
        (by nth_rw 2 [← hb_j]; exact (altLe_prependWord_iff_of_even hej pbj b _).mpr
              hb_le_qj)).symm⟩)
    · have hjbL := (altLt_prependWord_iff_of_odd hoj pbj (shift j L) (shift j b)).mp
        (by rwa [← hL_j, hb_j])
      have hqj_le_a : altLe (shift j b) a := not_altLt_iff_altLe.mp fun hlt ↦
        not_inAltIoo_zero_of_mem_omegaSpace hqj_mem ⟨hlt, altLt_trans hjbL (altLt_trans hjL hLb)⟩
      exact hk_min j hj1 hjk (Or.inr ⟨hoj, (h_pin a hab.1
        (by rw [hL_j]; exact (altLt_prependWord_iff_of_odd hoj pbj _ a).mpr hja)
        (by rw [← hb_j]; exact (altLe_prependWord_iff_of_odd hoj pbj a _).mpr hqj_le_a)).symm⟩)
  rcases hk_ret with ⟨hek, _⟩ | ⟨hok, _⟩
  · by_cases hmk : m < k
    · exact (Nat.eq_zero_or_pos m).elim (fun hm0 ↦ altLt_irrefl L (by simpa [hm0] using hmL))
        fun hm_pos ↦ hcheck_lt m hm_pos hmk ⟨hma, hmL⟩
    · have hsh : shift m L = shift (m - k) a := by
        rw [show L = prependWord w a from plateauLeftEndpoint_of_even a b hek,
          shift_ge_eq (not_lt.mp hmk), shift_prependWord]
      exact omegaSpace_anti_left_mono_right (altLe_refl a) (altLe_of_altLt hLb)
        hab.1 (m - k) (by rwa [← hsh])
  · have hL_eq : L = periodizeSeq b k := plateauLeftEndpoint_of_odd a b hok
    rw [hL_eq, shift_periodizeSeq_mod, ← hL_eq] at hma hmL
    exact (Nat.eq_zero_or_pos (m % k)).elim (fun hm0 ↦ altLt_irrefl L (by simpa [hm0] using hmL))
      fun hm_pos ↦ hcheck_lt (m % k) hm_pos (Nat.mod_lt m hk1) ⟨hma, hmL⟩
/-- At a finite boundary-return time `plateauReturnTime a b = k` with
`L = plateauLeftEndpoint a b k`, `omegaSpace a L \ omegaSpace a b` consists strictly of surviving
shift-preimages of `L`, and `symmDiff (omegaSpace a L) (omegaSpace a b)` is countable. -/
theorem countable_symmDiff_omegaSpace_plateauLeftEndpoint {a b : ℕ → Sym} {k : ℕ}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b)
    (hk : plateauReturnTime a b = (k : ℕ∞)) :
    let L := plateauLeftEndpoint a b k
    omegaSpace a b ⊆ omegaSpace a L ∧
      omegaSpace a L \ omegaSpace a b = {ω ∈ omegaSpace a L | ∃ r : ℕ, shift r ω = L} ∧
      (symmDiff (omegaSpace a L) (omegaSpace a b)).Countable := by
  obtain ⟨_, haL, hLb, _⟩ := plateauLeftEndpoint_props ha0 hb0 hab hk
  obtain ⟨hk1, hk_ret, _⟩ := plateauReturnTime_eq_natCast_iff.mp hk
  set L := plateauLeftEndpoint a b k
  have hsub := omegaSpace_anti_left_mono_right (altLe_refl a) (altLe_of_altLt hLb)
  have hsdiff : omegaSpace a L \ omegaSpace a b =
      {ω ∈ omegaSpace a L | ∃ r : ℕ, shift r ω = L} := ext fun ω ↦
    ⟨fun ⟨hωL, hωb⟩ ↦ ⟨hωL, hk_ret.elim
      (fun ⟨hek, hkb⟩ ↦ by
        have hL_eq : L = prependWord (prefixWord b k) a := plateauLeftEndpoint_of_even a b hek
        exact hL_eq ▸ exists_shift_eq_of_even_return hk1 hek hkb (hL_eq ▸ hωL) hωb)
      fun ⟨hok, hka⟩ ↦ by
        have hL_eq : L = periodizeSeq b k := plateauLeftEndpoint_of_odd a b hok
        exact hL_eq ▸ exists_shift_eq_of_odd_return hok hka (hL_eq ▸ hωL) hωb⟩,
      fun ⟨hωL, r, hr⟩ ↦ ⟨hωL, fun hωb ↦ hωb r (hr ▸ ⟨haL, hLb⟩)⟩⟩
  have hsymm : symmDiff (omegaSpace a L) (omegaSpace a b) = omegaSpace a L \ omegaSpace a b := by
    rw [symmDiff_def, sdiff_eq_empty.mpr hsub]; exact union_empty _
  exact ⟨hsub, hsdiff, hsymm ▸ hsdiff ▸ (countable_preimages_shift L).mono fun _ h ↦ h.2⟩
/-- For weak-admissible `(a, b)` with finite boundary-return time `plateauReturnTime a b = k`,
the left endpoint `L = plateauLeftEndpoint a b k` satisfies `L 0 = .two`, `a ≺ L ≺ b`,
`L ∈ omegaSpace a L`, and `symPlateau a b = (L, b]`. -/
theorem symPlateau_of_plateauReturnTime_eq_natCast {a b : ℕ → Sym} {k : ℕ}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b)
    (hk : plateauReturnTime a b = (k : ℕ∞)) :
    let L := plateauLeftEndpoint a b k
    L 0 = .two ∧ altLt a L ∧ altLt L b ∧ L ∈ omegaSpace a L ∧
      symPlateau a b = {ε | ε 0 = .two ∧ altLt L ε ∧ altLe ε b} ∧
      symPlateau a b = {ε | altLt L ε ∧ altLe ε b} := by
  obtain ⟨hL0, haL, hLb, hL_mem⟩ := plateauLeftEndpoint_props ha0 hb0 hab hk
  obtain ⟨_, hsdiff, _⟩ := countable_symmDiff_omegaSpace_plateauLeftEndpoint ha0 hb0 hab hk
  set L := plateauLeftEndpoint a b k
  have hmain : symPlateau a b = {ε | altLt L ε ∧ altLe ε b} := ext fun ε ↦
    ⟨fun ⟨_, hε_om⟩ ↦ ⟨not_altLe_iff_altLt.mp fun hle ↦
      not_inAltIoo_zero_of_mem_omegaSpace
        (hε_om ▸ omegaSpace_anti_left_mono_right (altLe_refl a) hle hL_mem) ⟨haL, hLb⟩,
      altLe_of_mem_omegaSpace_of_head_two ha0 hb0 (hε_om.symm ▸ hab.2)⟩,
      fun ⟨hLε, hεb⟩ ↦ ⟨head_two_of_altLe hL0 (altLe_of_altLt hLε),
        omegaSpace_eq_of_sdiff_preimages haL hLε hεb
          fun ω hωL hωb ↦ ((Set.ext_iff.mp hsdiff ω).mp ⟨hωL, hωb⟩).2⟩⟩
  exact ⟨hL0, haL, hLb, hL_mem,
    hmain.trans (set_head_two_and_eq fun _ h ↦ head_two_of_altLe hL0 (altLe_of_altLt h.1)).symm,
    hmain⟩
/-! ### 4. Non-self-admissible plateaux at `ellZero` -/
/-- For `s` with `s 0 = .two` and odd minimal right self-admissibility violating time `r ≥ 1`,
`R = prependWord (prefixWord s r) ellZero` satisfies `s ≺ R`, `omegaSpace ellZero s =
omegaSpace ellZero R`, and `IsSelfAdmissibleRight R`. -/
theorem odd_self_adjust_prependWord_ellZero {s : ℕ → Sym} {r : ℕ}
    (hs0 : s 0 = .two) (hr : 1 ≤ r) (hodd : Odd r)
    (hr_head : (shift r s) 0 = .two) (hr_lt : altLt (shift r s) s)
    (hr_min : ∀ j : ℕ, 1 ≤ j → j < r → ¬ ((shift j s) 0 = .two ∧ altLt (shift j s) s)) :
    let R := prependWord (prefixWord s r) ellZero
    altLt s R ∧ omegaSpace ellZero s = omegaSpace ellZero R ∧ IsSelfAdmissibleRight R := by
  set p := prefixWord s r; set R := prependWord p ellZero
  have hsR : altLt s R := altLt_of_altLe_of_altLt
    (by conv_lhs => rw [← prependWord_prefixWord_shift s r]
        exact (altLe_prependWord_iff_of_odd hodd p (shift r s) rZero).mpr
          (altLe_rZero_of_head_two hr_head))
    ((altLt_prependWord_iff_of_odd hodd p rZero ellZero).mpr altLt_ellZero_rZero)
  have hom_eq : omegaSpace ellZero s = omegaSpace ellZero R := Subset.antisymm (fun w hw ↦ by
    by_contra hnot; rw [mem_omegaSpace_iff] at hnot; push Not at hnot
    obtain ⟨k, hka, hkR⟩ := hnot; set u := shift k w
    have hsu : altLe s u := not_altLt_iff_altLe.mp fun hlt ↦ hw k ⟨hka, hlt⟩
    have hpu : prefixWord u r = p := prefixWord_eq_of_altLe_of_prefixWord_eq hsu
      (altLe_of_altLt hkR) (prefixWord_prependWord _ _).symm
    have hu_eq : prependWord p (shift r u) = u := by rw [← hpu, prependWord_prefixWord_shift]
    exact mapsTo_shift_omegaSpace ellZero s k hw r
      ⟨(altLt_prependWord_iff_of_odd hodd p (shift r u) ellZero).mp (by rwa [hu_eq]),
        altLt_of_altLe_of_altLt ((altLe_prependWord_iff_of_odd hodd p (shift r s) (shift r u)).mp
          (by rwa [prependWord_prefixWord_shift, hu_eq])) hr_lt⟩)
    (omegaSpace_anti_left_mono_right (altLe_refl _) (altLe_of_altLt hsR))
  refine ⟨hsR, hom_eq, isSelfAdmissibleRight_iff.mpr
    ⟨(prependWord_lt p ellZero hr).trans hs0, fun j hj1 ⟨hj_head, hj_lt⟩ ↦ ?_⟩⟩
  by_cases hjr : j < r
  · have hjs_head : (shift j s) 0 = .two := by
      have : R j = s j := by simp [R, p, hjr]
      simpa [shift_apply, this] using hj_head
    have hs_js := not_altLt_iff_altLe.mp fun hlt ↦ hr_min j hj1 hjr ⟨hjs_head, hlt⟩
    set h := r - j; set p₁ := prefixWord s h; have hhr : h < r := by omega
    have hjh : j + h = r := Nat.add_sub_of_le (le_of_lt hjr)
    have hp_jR : prefixWord (shift j R) h = prefixWord (shift j s) h :=
      prefixWord_eq_iff.mpr fun i hi ↦ by simp [R, p, shift_apply, show j + i < r by omega]
    have hp_R : prefixWord R h = p₁ := prefixWord_eq_iff.mpr fun i hi ↦ by simp [R, p, hi.trans hhr]
    have hp_eq : prefixWord (shift j s) h = p₁ := altWordLe_antisymm
      (by rw [← hp_jR, ← hp_R]; exact altWordLe_prefixWord_of_altLe (altLe_of_altLt hj_lt) h)
      (altWordLe_prefixWord_of_altLe hs_js h)
    have hR_cmp : altLt (prependWord p₁ ellZero) (prependWord p₁ (shift h R)) := by
      conv at hj_lt => lhs; rw [← prependWord_prefixWord_shift (shift j R) h, hp_jR, hp_eq,
        ← shift_add, hjh, shift_prependWord]
      conv at hj_lt => rhs; rw [← prependWord_prefixWord_shift R h, hp_R]
      exact hj_lt
    have hs_cmp : altLe (prependWord p₁ (shift h s)) (prependWord p₁ (shift r s)) := by
      conv at hs_js => lhs; rw [← prependWord_prefixWord_shift s h]
      conv at hs_js =>
        rhs; rw [← prependWord_prefixWord_shift (shift j s) h, hp_eq, ← shift_add, hjh]
      exact hs_js
    rcases Nat.even_or_odd h with heh | hoh
    · have hhR2 := altLt_ellZero_iff_head_two.mp ((altLt_prependWord_iff_of_even heh p₁ _ _).mp
        hR_cmp)
      exact hr_min h (by omega) hhr ⟨by simpa [R, p, shift_apply, hhr] using hhR2,
        altLt_of_altLe_of_altLt ((altLe_prependWord_iff_of_even heh p₁ _ _).mp hs_cmp) hr_lt⟩
    · have hhs2 := head_two_of_altLe hr_head ((altLe_prependWord_iff_of_odd hoh p₁ _ _).mp hs_cmp)
      exact altLt_asymm ((altLt_prependWord_iff_of_odd hoh p₁ ellZero (shift h R)).mp hR_cmp)
        (altLt_ellZero_iff_head_two.mpr (by simpa [R, p, shift_apply, hhr] using hhs2))
  · rw [shift_ge_eq (not_lt.mp hjr), shift_prependWord] at hj_head hj_lt
    rcases Nat.eq_zero_or_pos (j - r) with hd0 | hd_pos
    · rw [hd0, shift_zero, ellZero_zero] at hj_head; cases hj_head
    · rw [show j - r = (j - r - 1) + 1 by omega, ellZero_def, shift_succ_consSym] at hj_head hj_lt
      exact (shift_eZero_eq_or (j - r - 1)).elim
        (fun he0 ↦ by rw [he0, eZero_zero] at hj_head; cases hj_head)
        fun he1 ↦ not_altLt_eOne R (he1 ▸ hj_lt)
/-- Even-case plateau at `ellZero` for a non-self-admissible right boundary `b` with minimal
violating time `n ≥ 1`: `symPlateau ellZero b = [(b|_n) r_0, (b|_n)^∞]`. -/
theorem symPlateau_ellZero_of_min_even {b : ℕ → Sym} {n : ℕ}
    (hb0 : b 0 = .two) (hn : 1 ≤ n) (heven : Even n)
    (hn_head : (shift n b) 0 = .two) (hn_lt : altLt (shift n b) b)
    (hn_min : ∀ r : ℕ, 1 ≤ r → r < n → ¬ ((shift r b) 0 = .two ∧ altLt (shift r b) b)) :
    let bL := prependWord (prefixWord b n) rZero; let b' := periodizeSeq b n
    symPlateau ellZero b = {ε | ε 0 = .two ∧ altLe bL ε ∧ altLe ε b'} ∧
      symPlateau ellZero b = {ε | altLe bL ε ∧ altLe ε b'} := by
  obtain ⟨hb'_adm, hev, _, _⟩ := right_self_adjust_of_min ellZero_zero hb0 hn hn_head hn_lt hn_min
  obtain ⟨_, hom_bb', hleast⟩ := hev heven
  set p := prefixWord b n; set bL := prependWord p rZero; set b' := periodizeSeq b n
  have hret : plateauReturnTime ellZero b' = (n : ℕ∞) := plateauReturnTime_eq_natCast_iff.mpr
    ⟨hn, Or.inl ⟨heven, shift_periodizeSeq_self b n⟩, fun r hr1 hrn h ↦ h.elim
      (fun ⟨hre, hrs⟩ ↦ hleast r hr1 hrn hre hrs) fun ⟨_, hrs⟩ ↦ shift_ellZero_ne_self hn
        (by rw [← hrs, ← shift_add, add_comm, shift_add, shift_periodizeSeq_self])⟩
  have hp := (symPlateau_of_plateauReturnTime_eq_natCast ellZero_zero hb'_adm.1
    ⟨ellZero_mem_omegaSpace b', hb'_adm.2⟩ hret).2.2.2.2.2
  have hL : plateauLeftEndpoint ellZero b' n = prependWord p ellZero := by
    rw [plateauLeftEndpoint_of_even _ _ heven, prefixWord_periodizeSeq]
  have hp0 : prefixWord (prependWord p ellZero) n = prefixWord bL n := by simp [bL]
  have hiff : ∀ ε, altLt (prependWord p ellZero) ε ↔ altLe bL ε := fun ε ↦
    ⟨fun h1 ↦ not_altLt_iff_altLe.mp fun h2 ↦ by
      have hpε : prefixWord ε n = p := (prefixWord_eq_of_altLe_of_prefixWord_eq
        (altLe_of_altLt h1) (altLe_of_altLt h2) hp0).trans (prefixWord_prependWord p ellZero)
      have hε : prependWord p (shift n ε) = ε := by rw [← hpε, prependWord_prefixWord_shift]
      exact not_exists_altLt_between_ellZero_rZero ⟨shift n ε,
        (altLt_prependWord_iff_of_even heven p ellZero (shift n ε)).mp (hε.symm ▸ h1),
        (altLt_prependWord_iff_of_even heven p (shift n ε) rZero).mp (hε.symm ▸ h2)⟩,
      altLt_of_altLt_of_altLe ((altLt_prependWord_iff_of_even heven p ellZero rZero).mpr
        altLt_ellZero_rZero)⟩
  have hmain : symPlateau ellZero b = {ε | altLe bL ε ∧ altLe ε b'} := by
    rw [show symPlateau ellZero b = symPlateau ellZero b' by ext ε; simp [b', hom_bb']]
    dsimp only [b'] at hp hL ⊢; rw [hp, hL]; ext ε; simp [hiff ε]
  have hbL0 : bL 0 = .two := (prependWord_lt p rZero hn).trans hb0
  exact ⟨hmain.trans (set_head_two_and_eq fun _ h ↦ head_two_of_altLe hbL0 h.1).symm, hmain⟩
/-- Odd-case plateau at `ellZero` for a non-self-admissible right boundary `b` with minimal
violating time `n ≥ 1`: `symPlateau ellZero b = ((b|_n)^∞, (b|_n) \ell_0]`, where `(b|_n) \ell_0`
is right self-admissible and nonperiodic. -/
theorem symPlateau_ellZero_of_min_odd {b : ℕ → Sym} {n : ℕ}
    (hb0 : b 0 = .two) (hn : 1 ≤ n) (hodd : Odd n)
    (hn_head : (shift n b) 0 = .two) (hn_lt : altLt (shift n b) b)
    (hn_min : ∀ r : ℕ, 1 ≤ r → r < n → ¬ ((shift r b) 0 = .two ∧ altLt (shift r b) b)) :
    let b' := periodizeSeq b n; let bR := prependWord (prefixWord b n) ellZero
    IsSelfAdmissibleRight bR ∧ (∀ q : ℕ, 1 ≤ q → shift q bR ≠ bR) ∧
      symPlateau ellZero b = {ε | ε 0 = .two ∧ altLt b' ε ∧ altLe ε bR} ∧
      symPlateau ellZero b = {ε | altLt b' ε ∧ altLe ε bR} := by
  obtain ⟨_, hom_bbR, hbR_adm⟩ :=
    odd_self_adjust_prependWord_ellZero hb0 hn hodd hn_head hn_lt hn_min
  set p := prefixWord b n; set b' := periodizeSeq b n; set bR := prependWord p ellZero
  have hret : plateauReturnTime ellZero bR = (n : ℕ∞) := plateauReturnTime_eq_natCast_iff.mpr
    ⟨hn, Or.inr ⟨hodd, shift_prependWord p ellZero⟩, fun r hr1 hrn h ↦ h.elim
      (fun ⟨_, hrs⟩ ↦ shift_prependWord_ellZero_ne_self p hr1 hrs) fun ⟨_, hrs⟩ ↦
        shift_ellZero_ne_self (by omega : 1 ≤ n - r) (by
          rw [← hrs, ← shift_add, Nat.add_sub_of_le (le_of_lt hrn), shift_prependWord]
          exact hrs.symm)⟩
  obtain ⟨_, _, _, _, hp_two, hp⟩ := symPlateau_of_plateauReturnTime_eq_natCast
    ellZero_zero hbR_adm.1 ⟨ellZero_mem_omegaSpace bR, hbR_adm.2⟩ hret
  have hL : plateauLeftEndpoint ellZero bR n = b' := by
    rw [plateauLeftEndpoint_of_odd _ _ hodd]; ext k; simp [bR, b', p, Nat.mod_lt k hn]
  have hplat_eq : symPlateau ellZero b = symPlateau ellZero bR := by ext ε; simp [bR, p, hom_bbR]
  dsimp only [bR, p] at hp_two hp hL ⊢; rw [hL] at hp_two hp
  exact ⟨hbR_adm, fun q hq ↦ shift_prependWord_ellZero_ne_self p hq,
    hplat_eq.trans hp_two, hplat_eq.trans hp⟩
/-- Specialization of `symPlateau_ellZero_of_min_even` to `firstRightSelfViolatingTime b`. -/
theorem symPlateau_ellZero_of_not_isSelfAdmissibleRight_even {b : ℕ → Sym}
    (hb0 : b 0 = .two) (hnot : ¬ IsSelfAdmissibleRight b)
    (heven : Even (firstRightSelfViolatingTime b)) :
    let n := firstRightSelfViolatingTime b
    let bL := prependWord (prefixWord b n) rZero; let b' := periodizeSeq b n
    symPlateau ellZero b = {ε | ε 0 = .two ∧ altLe bL ε ∧ altLe ε b'} ∧
      symPlateau ellZero b = {ε | altLe bL ε ∧ altLe ε b'} := by
  obtain ⟨hn1, hn_head, hn_lt, hn_min, _⟩ := firstRightSelfViolatingTime_spec hb0 hnot
  exact symPlateau_ellZero_of_min_even hb0 hn1 heven hn_head hn_lt hn_min
/-- Specialization of `symPlateau_ellZero_of_min_odd` to `firstRightSelfViolatingTime b`. -/
theorem symPlateau_ellZero_of_not_isSelfAdmissibleRight_odd {b : ℕ → Sym}
    (hb0 : b 0 = .two) (hnot : ¬ IsSelfAdmissibleRight b)
    (hodd : Odd (firstRightSelfViolatingTime b)) :
    let n := firstRightSelfViolatingTime b
    let b' := periodizeSeq b n; let bR := prependWord (prefixWord b n) ellZero
    IsSelfAdmissibleRight bR ∧ (∀ q : ℕ, 1 ≤ q → shift q bR ≠ bR) ∧
      symPlateau ellZero b = {ε | ε 0 = .two ∧ altLt b' ε ∧ altLe ε bR} ∧
      symPlateau ellZero b = {ε | altLt b' ε ∧ altLe ε bR} := by
  obtain ⟨hn1, hn_head, hn_lt, hn_min, _⟩ := firstRightSelfViolatingTime_spec hb0 hnot
  exact symPlateau_ellZero_of_min_odd hb0 hn1 hodd hn_head hn_lt hn_min

/-! ### 5. Singleton plateaux and complete plateau classification -/

private theorem adjacent_omegaSpace_diff_head {a b x y : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b)
    (hx : x ∈ omegaSpace a b) (hy : y ∈ omegaSpace a b) (hxy : altLt x y)
    (hgap : ∀ z ∈ omegaSpace a b, ¬ (altLt x z ∧ altLt z y)) (hhead : x 0 ≠ y 0) :
    x = a ∧ y = b := by
  have hx0 : x 0 = .one := (Sym.eq_one_or_eq_two (x 0)).elim id fun hx2 ↦
    (Sym.eq_one_or_eq_two (y 0)).elim
      (fun hy1 ↦ (altLt_asymm hxy (altLt_of_head_one_two hy1 hx2)).elim)
      (fun hy2 ↦ (hhead (hx2.trans hy2.symm)).elim)
  have hy0 : y 0 = .two := (Sym.eq_one_or_eq_two (y 0)).elim
    (fun hy1 ↦ (hhead (hx0.trans hy1.symm)).elim) id
  exact ⟨altLe_antisymm (altLe_of_mem_omegaSpace_of_head_one hb0 hx0 hx)
      (not_altLt_iff_altLe.mp fun hlt ↦ hgap a hab.1 ⟨hlt, altLt_of_head_one_two ha0 hy0⟩),
    altLe_antisymm (not_altLt_iff_altLe.mp fun hlt ↦
      hgap b hab.2 ⟨altLt_of_head_one_two hx0 hb0, hlt⟩)
      (altLe_of_mem_omegaSpace_of_head_two ha0 hy0 hy)⟩
private theorem adjacent_omegaSpace_same_head_shift {a b x y : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two)
    (hx : x ∈ omegaSpace a b) (hy : y ∈ omegaSpace a b) (hxy : altLt x y)
    (hgap : ∀ z ∈ omegaSpace a b, ¬ (altLt x z ∧ altLt z y)) (hhead : x 0 = y 0) :
    altLt (shift 1 y) (shift 1 x) ∧
      ∀ z ∈ omegaSpace a b, ¬ (altLt (shift 1 y) z ∧ altLt z (shift 1 x)) := by
  set s := x 0; have hx_eq : consSym s (shift 1 x) = x := consSym_head_shift_one x
  have hy_eq : consSym s (shift 1 y) = y := by conv_rhs => rw [← consSym_head_shift_one y, ← hhead]
  refine ⟨(altLt_consSym_iff s (shift 1 x) (shift 1 y)).mp (by rw [hx_eq, hy_eq]; exact hxy),
    fun z hz ⟨hzy, hxz⟩ ↦ ?_⟩
  have hw_mem : consSym s z ∈ omegaSpace a b := by
    rcases Sym.eq_one_or_eq_two s with hs1 | hs2
    · have hy' : consSym .one (shift 1 y) ∈ omegaSpace a b := by rwa [← hs1, hy_eq]
      rw [hs1]; exact (consSym_one_mem_omegaSpace_iff ha0 hb0 z).mpr ⟨hz,
        altLe_trans ((consSym_one_mem_omegaSpace_iff ha0 hb0 (shift 1 y)).mp hy').2
          (altLe_of_altLt hzy)⟩
    · have hx' : consSym .two (shift 1 x) ∈ omegaSpace a b := by rwa [← hs2, hx_eq]
      rw [hs2]; exact (consSym_two_mem_omegaSpace_iff ha0 hb0 z).mpr ⟨hz,
        altLe_trans (altLe_of_altLt hxz)
          ((consSym_two_mem_omegaSpace_iff ha0 hb0 (shift 1 x)).mp hx').2⟩
  exact hgap (consSym s z) hw_mem ⟨by rw [← hx_eq, altLt_consSym_iff]; exact hxz,
    by rw [← hy_eq, altLt_consSym_iff]; exact hzy⟩

/-- For weak-admissible `(a, b)` with `a 0 = .one` and `b 0 = .two`, `symPlateau a b = {b}` iff
`plateauReturnTime a b = ⊤`. -/
theorem symPlateau_eq_singleton_iff_plateauReturnTime_eq_top {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b) :
    symPlateau a b = {b} ↔ plateauReturnTime a b = ⊤ := by
  refine ⟨fun hsing ↦ ?_, fun htop ↦ Subset.antisymm (fun ε ⟨hε0, hε_om⟩ ↦ ?_)
    (singleton_subset_iff.mpr (self_mem_symPlateau hb0))⟩
  · by_contra hne_top; obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
    obtain ⟨hL0, _, _, _, _, hplat⟩ :=
      symPlateau_of_plateauReturnTime_eq_natCast ha0 hb0 hab hk.symm
    obtain ⟨hk1, hk_ret, _⟩ := plateauReturnTime_eq_natCast_iff.mp hk.symm
    set L := plateauLeftEndpoint a b k; set w := prefixWord b k; set ε := prependWord w rZero
    have hLε_εb : altLt L ε ∧ altLt ε b := by
      rcases hk_ret with ⟨hek, hkb⟩ | ⟨hok, hka⟩
      · have hr_lt_b : altLt rZero b := altLt_iff_altLe_and_ne.mpr
          ⟨altLe_rZero_of_head_two hb0, fun h ↦ shift_rZero_ne_self hk1 (h.symm ▸ hkb)⟩
        rw [show L = prependWord w a from plateauLeftEndpoint_of_even a b hek]
        refine ⟨(altLt_prependWord_iff_of_even hek w a rZero).mpr
          (altLt_of_head_one_two ha0 rZero_zero), ?_⟩
        conv_rhs => rw [← prependWord_prefixWord_shift b k, hkb]
        exact (altLt_prependWord_iff_of_even hek w rZero b).mpr hr_lt_b
      · have hL_eq : L = periodizeSeq b k := plateauLeftEndpoint_of_odd a b hok
        have hr_lt_L : altLt rZero L := altLt_iff_altLe_and_ne.mpr ⟨altLe_rZero_of_head_two hL0,
          fun h ↦ shift_rZero_ne_self hk1 (h.symm ▸ hL_eq ▸ shift_periodizeSeq_self b k)⟩
        refine ⟨by conv_lhs => rw [hL_eq, periodizeSeq_eq_prependWord b k, ← hL_eq]
                   exact (altLt_prependWord_iff_of_odd hok w L rZero).mpr hr_lt_L, ?_⟩
        conv_rhs => rw [← prependWord_prefixWord_shift b k, hka]
        exact (altLt_prependWord_iff_of_odd hok w rZero a).mpr
          (altLt_of_head_one_two ha0 rZero_zero)
    have hε_mem : ε ∈ symPlateau a b := by rw [hplat]; exact ⟨hLε_εb.1, altLe_of_altLt hLε_εb.2⟩
    rw [hsing, mem_singleton_iff] at hε_mem; exact altLt_irrefl b (hε_mem ▸ hLε_εb.2)
  · classical
    rw [mem_singleton_iff]; by_contra hε_ne
    have hεb : altLt ε b := altLt_iff_altLe_and_ne.mpr
      ⟨altLe_of_mem_omegaSpace_of_head_two ha0 hb0 (hε_om.symm ▸ hab.2), hε_ne⟩
    have hb_ε1 : altLt (shift 1 b) (shift 1 ε) := by
      have h := hεb; conv_lhs at h => rw [← consSym_head_shift_one ε, hε0]
      conv_rhs at h => rw [← consSym_head_shift_one b, hb0]
      exact (altLt_consSym_iff .two (shift 1 ε) (shift 1 b)).mp h
    set S := omegaSpace a b
    let adj (x y : ℕ → Sym) : Prop := altLt x y ∧ ∀ z ∈ S, ¬ (altLt x z ∧ altLt z y)
    have hno_between : ∀ η ∈ S, ¬ (altLt (shift 1 b) η ∧ altLe η (shift 1 ε)) := fun η hη ⟨h1, h2⟩ ↦
      not_inAltIoo_zero_of_mem_omegaSpace
        (hε_om ▸ (consSym_two_mem_omegaSpace_iff ha0 hε0 η).mpr ⟨hε_om.symm ▸ hη, h2⟩)
        ⟨altLt_of_head_one_two ha0 (consSym_zero .two η), by
          conv_rhs => rw [← consSym_head_shift_one b, hb0]
          exact (altLt_consSym_iff .two η (shift 1 b)).mpr h1⟩
    obtain ⟨ν, ⟨hνS, hε1_ν⟩, hν_min⟩ := exists_altMin_of_isClosed_nonempty
      ((isClosed_omegaSpace a b).inter (isClosed_altLe_right (shift 1 ε)))
      ⟨eOne, eOne_mem_omegaSpace a b, altLe_eOne (shift 1 ε)⟩
    set x₀ := shift 1 b; have hx₀S : x₀ ∈ S := mapsTo_shift_omegaSpace a b 1 hab.2
    have hx₀ν : altLt x₀ ν := altLt_of_altLt_of_altLe hb_ε1 hε1_ν
    have hgap₀ : ∀ z ∈ S, ¬ (altLt x₀ z ∧ altLt z ν) := fun z hz ⟨h1, h2⟩ ↦
      (Classical.em (altLe (shift 1 ε) z)).elim
        (fun hle ↦ not_altLt_iff_altLe.mpr (hν_min z ⟨hz, hle⟩) h2)
        fun hle ↦ hno_between z hz ⟨h1, altLe_of_altLt (not_altLe_iff_altLt.mp hle)⟩
    have hex : ∃ r : ℕ, x₀ r ≠ ν r := Function.ne_iff.mp (altLt_iff_altLe_and_ne.mp hx₀ν).2
    let r := Nat.find hex
    have hr_diff : (shift r x₀) 0 ≠ (shift r ν) 0 := by simpa [shift_apply] using Nat.find_spec hex
    have hr_same : ∀ j < r, (shift j x₀) 0 = (shift j ν) 0 := fun j hj ↦ by
      simpa [shift_apply] using not_ne_iff.mp (Nat.find_min hex hj)
    have hstep : ∀ j ≤ r, (Even j → adj (shift j x₀) (shift j ν)) ∧
        (Odd j → adj (shift j ν) (shift j x₀)) := fun j hjr ↦ by
      induction j with
      | zero => exact ⟨fun _ ↦ ⟨by simpa using hx₀ν, fun z hz h ↦ hgap₀ z hz (by simpa using h)⟩,
          fun ho ↦ (Nat.not_even_iff_odd.mpr ho Even.zero).elim⟩
      | succ j ih =>
        have hjl : j < r := Nat.lt_of_succ_le hjr; obtain ⟨ihe, iho⟩ := ih (le_of_lt hjl)
        have hxjS := mapsTo_shift_omegaSpace a b j hx₀S
        have hνjS := mapsTo_shift_omegaSpace a b j hνS
        rcases Nat.even_or_odd j with hej | hoj
        · obtain ⟨hlt_j, hgap_j⟩ := ihe hej
          have hnext := adjacent_omegaSpace_same_head_shift ha0 hb0 hxjS hνjS hlt_j hgap_j
            (hr_same j hjl)
          exact ⟨fun he_s ↦ (Nat.not_even_iff_odd.mpr hej.add_one he_s).elim,
            fun _ ↦ by dsimp [adj]; rwa [shift_add j 1 x₀, shift_add j 1 ν]⟩
        · obtain ⟨hlt_j, hgap_j⟩ := iho hoj
          have hnext := adjacent_omegaSpace_same_head_shift ha0 hb0 hνjS hxjS hlt_j hgap_j
            (hr_same j hjl).symm
          exact ⟨fun _ ↦ by dsimp [adj]; rwa [shift_add j 1 x₀, shift_add j 1 ν],
            fun ho_s ↦ (Nat.not_even_iff_odd.mpr ho_s hoj.add_one).elim⟩
    have hx_rS := mapsTo_shift_omegaSpace a b r hx₀S
    have hν_rS := mapsTo_shift_omegaSpace a b r hνS
    have hx_r_eq : shift r x₀ = shift (r + 1) b := by rw [Nat.add_comm r 1, shift_add]
    have hno_ret := plateauReturnTime_eq_top_iff.mp htop (r + 1) (by omega)
    rcases Nat.even_or_odd r with her | hor
    · obtain ⟨hlt_r, hgap_r⟩ := (hstep r (le_refl r)).1 her
      exact hno_ret (Or.inr ⟨her.add_one,
        hx_r_eq ▸ (adjacent_omegaSpace_diff_head ha0 hb0 hab hx_rS hν_rS hlt_r hgap_r hr_diff).1⟩)
    · obtain ⟨hlt_r, hgap_r⟩ := (hstep r (le_refl r)).2 hor
      exact hno_ret (Or.inl ⟨hor.add_one, hx_r_eq ▸
        (adjacent_omegaSpace_diff_head ha0 hb0 hab hν_rS hx_rS hlt_r hgap_r hr_diff.symm).2⟩)
/-- Complete structure theorem for the symbolic right-boundary plateau `symPlateau a b` of a
weak-admissible pair `(a, b)` with `a 0 = .one` and `b 0 = .two`. -/
theorem symPlateau_structure {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b) :
    (∀ k : ℕ, plateauReturnTime a b = (k : ℕ∞) →
        let L := plateauLeftEndpoint a b k
        L 0 = .two ∧ altLt a L ∧ altLt L b ∧ L ∈ omegaSpace a L ∧
          symPlateau a b = {ε | ε 0 = .two ∧ altLt L ε ∧ altLe ε b} ∧
          symPlateau a b = {ε | altLt L ε ∧ altLe ε b}) ∧
      (plateauReturnTime a b < ⊤ →
        let L := plateauLeftEndpoint a b (plateauReturnTime a b).toNat
        L 0 = .two ∧ altLt a L ∧ altLt L b ∧ L ∈ omegaSpace a L ∧
          symPlateau a b = {ε | ε 0 = .two ∧ altLt L ε ∧ altLe ε b} ∧
          symPlateau a b = {ε | altLt L ε ∧ altLe ε b}) ∧
      (plateauReturnTime a b = ⊤ ↔ symPlateau a b = {b}) := by
  refine ⟨fun k hk ↦ symPlateau_of_plateauReturnTime_eq_natCast ha0 hb0 hab hk, fun hlt_top ↦ ?_,
    (symPlateau_eq_singleton_iff_plateauReturnTime_eq_top ha0 hb0 hab).symm⟩
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt_top.ne_top
  rw [show (plateauReturnTime a b).toNat = k by simp [← hk]]
  exact symPlateau_of_plateauReturnTime_eq_natCast ha0 hb0 hab hk.symm
/-! ### 6. Concrete boundary-return and singleton plateau examples -/
/-- Periodic left boundary `a = (112)^∞` used in the plateau examples. -/
def exPlateauLeft : ℕ → Sym := periodicWord (by decide : 1 ≤ 3) ![.one, .one, .two]
/-- Periodic right boundary `b₁ = (221)^∞` illustrating an even self-return plateau. -/
def exPlateauRight1 : ℕ → Sym := periodicWord (by decide : 1 ≤ 3) ![.two, .two, .one]
/-- Preperiodic right boundary `b₂ = 221(112)^∞` illustrating an odd left-arrival plateau. -/
def exPlateauRight2 : ℕ → Sym := prependWord ![.two, .two, .one] exPlateauLeft
/-- Preperiodic right boundary `b = 22 1^∞` for the eventually periodic singleton plateau. -/
def exSingletonRight : ℕ → Sym := consSym .two (consSym .two (fun _ ↦ .one))
private theorem shift_three_exPlateauLeft : shift 3 exPlateauLeft = exPlateauLeft :=
  shift_periodicWord_self _ _
private theorem shift_three_exPlateauRight1 : shift 3 exPlateauRight1 = exPlateauRight1 :=
  shift_periodicWord_self _ _
private theorem altLt_at_one {u v : ℕ → Sym} (h0 : u 0 = v 0) (h1 : v 1 < u 1) : altLt u v :=
  ⟨1, fun j hj ↦ by interval_cases j; exact h0, Or.inr ⟨⟨0, rfl⟩, h1⟩⟩
private theorem altLt_at_two {u v : ℕ → Sym} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 < v 2) :
    altLt u v := ⟨2, fun j hj ↦ by interval_cases j <;> assumption, Or.inl ⟨⟨1, rfl⟩, h2⟩⟩
private theorem exPlateauLeft_mem_omegaSpace_of_two_two {b : ℕ → Sym}
    (hb0 : b 0 = .two) (hb1 : b 1 = .two) : exPlateauLeft ∈ omegaSpace exPlateauLeft b := by
  intro m ⟨h1, h2⟩; rw [shift_mod_of_shift_eq shift_three_exPlateauLeft m] at h1 h2
  have hm := Nat.mod_lt m (by omega : 0 < 3); interval_cases m % 3
  · exact altLt_irrefl _ (by simpa using h1)
  · exact altLt_asymm h1 (altLt_at_one (by decide) (by decide))
  · exact altLt_asymm h2 (altLt_at_one hb0 (by rw [hb1]; decide))
/-- Concrete two-boundary-return plateau example for `a = (112)^∞`, `b₁ = (221)^∞`, and
`b₂ = 221(112)^∞`. -/
theorem exTwoReturnPlateaux :
    IsWeakAdmissible exPlateauLeft exPlateauRight1 ∧
      IsWeakAdmissible exPlateauLeft exPlateauRight2 ∧
      evenSelfReturn exPlateauRight1 = 6 ∧ oddLeftArrival exPlateauLeft exPlateauRight1 = ⊤ ∧
      symPlateau exPlateauLeft exPlateauRight1 =
        {ε | altLt (prependWord ![.two, .two, .one, .two, .two, .one] exPlateauLeft) ε ∧
          altLe ε exPlateauRight1} ∧
      evenSelfReturn exPlateauRight2 = ⊤ ∧ oddLeftArrival exPlateauLeft exPlateauRight2 = 3 ∧
      symPlateau exPlateauLeft exPlateauRight2 =
        {ε | altLt exPlateauRight1 ε ∧ altLe ε exPlateauRight2} ∧
      omegaSpace exPlateauLeft exPlateauRight2 ⊂ omegaSpace exPlateauLeft exPlateauRight1 := by
  have hw1 : IsWeakAdmissible exPlateauLeft exPlateauRight1 :=
    ⟨exPlateauLeft_mem_omegaSpace_of_two_two (by decide) (by decide), fun m ⟨h1, h2⟩ ↦ by
      rw [shift_mod_of_shift_eq shift_three_exPlateauRight1 m] at h1 h2
      have hm := Nat.mod_lt m (by omega : 0 < 3); interval_cases m % 3
      · exact altLt_irrefl _ (by simpa using h2)
      · exact altLt_asymm h2 (altLt_at_one (by decide) (by decide))
      · exact altLt_asymm h1 (altLt_at_one (by decide) (by decide))⟩
  have ha_in_2 : exPlateauLeft ∈ omegaSpace exPlateauLeft exPlateauRight2 :=
    exPlateauLeft_mem_omegaSpace_of_two_two (by decide) (by decide)
  have hw2 : IsWeakAdmissible exPlateauLeft exPlateauRight2 := ⟨ha_in_2, fun m ⟨h1, h2⟩ ↦ by
    by_cases hm3 : m < 3
    · interval_cases m
      · exact altLt_irrefl _ (by simpa using h2)
      · exact altLt_asymm h2 (altLt_at_one (by decide) (by decide))
      · exact altLt_asymm h1 (altLt_at_two (by decide) (by decide) (by decide))
    · have hsh : shift m exPlateauRight2 = shift (m - 3) exPlateauLeft := by
        unfold exPlateauRight2; rw [shift_ge_eq (not_lt.mp hm3), shift_prependWord]
      exact ha_in_2 (m - 3) (by rwa [← hsh])⟩
  have hev1 : evenSelfReturn exPlateauRight1 = 6 := by
    change evenSelfReturn exPlateauRight1 = ((6 : ℕ) : ℕ∞)
    refine evenSelfReturn_eq_natCast_iff.mpr
      ⟨by omega, ⟨3, rfl⟩, ?_, fun r hr1 hr6 ⟨j, hrj⟩ hper ↦ ?_⟩
    · ext k; simp [exPlateauRight1, show (6 + k) % 3 = k % 3 by omega]
    · rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;> subst hrj <;>
        [have := congr_fun hper 0; have := congr_fun hper 1] <;> revert this <;> decide
  have hod1 : oddLeftArrival exPlateauLeft exPlateauRight1 = ⊤ := oddLeftArrival_eq_top_iff.mpr
    fun r _ hsh ↦ by
      rw [shift_mod_of_shift_eq shift_three_exPlateauRight1 r] at hsh
      have hr := Nat.mod_lt r (by omega : 0 < 3)
      interval_cases r % 3 <;> [have := congr_fun hsh 0; have := congr_fun hsh 0;
        have := congr_fun hsh 1] <;> revert this <;> decide
  have hret1 : plateauReturnTime exPlateauLeft exPlateauRight1 = ((6 : ℕ) : ℕ∞) := by
    rw [plateauReturnTime_def, hev1, hod1]; rfl
  have hplat1 : symPlateau exPlateauLeft exPlateauRight1 =
      {ε | altLt (prependWord ![.two, .two, .one, .two, .two, .one] exPlateauLeft) ε ∧
        altLe ε exPlateauRight1} := by
    have hp :=
      (symPlateau_of_plateauReturnTime_eq_natCast (by decide) (by decide) hw1 hret1).2.2.2.2.2
    have hL : plateauLeftEndpoint exPlateauLeft exPlateauRight1 6 =
        prependWord ![.two, .two, .one, .two, .two, .one] exPlateauLeft := by
      rw [plateauLeftEndpoint_of_even _ _ ⟨3, rfl⟩]; congr 1; ext i; fin_cases i <;> decide
    rwa [hL] at hp
  have hev2 : evenSelfReturn exPlateauRight2 = ⊤ := evenSelfReturn_eq_top_iff.mpr
    fun r hr1 ⟨j, hrj⟩ hper ↦ by
      by_cases hr2 : r = 2
      · subst hr2; have := congr_fun hper 0; revert this; decide
      · have hr_sh : shift r exPlateauRight2 = shift (r - 3) exPlateauLeft := by
          unfold exPlateauRight2; rw [shift_ge_eq (by omega : 3 ≤ r), shift_prependWord]
        have hper3 : shift 3 exPlateauRight2 = exPlateauRight2 := by
          rw [← hper, hr_sh, ← shift_add, add_comm, shift_add, shift_three_exPlateauLeft]
        have := congr_fun hper3 0; revert this; decide
  have hod2 : oddLeftArrival exPlateauLeft exPlateauRight2 = 3 := by
    change oddLeftArrival exPlateauLeft exPlateauRight2 = ((3 : ℕ) : ℕ∞)
    refine oddLeftArrival_eq_natCast_iff.mpr
      ⟨⟨1, rfl⟩, shift_prependWord _ _, fun r hr3 ⟨j, hrj⟩ hsh ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    subst hrj; have := congr_fun hsh 0; revert this; decide
  have hret2 : plateauReturnTime exPlateauLeft exPlateauRight2 = ((3 : ℕ) : ℕ∞) := by
    rw [plateauReturnTime_def, hev2, hod2]; rfl
  have hL2 : plateauLeftEndpoint exPlateauLeft exPlateauRight2 3 = exPlateauRight1 := by
    rw [plateauLeftEndpoint_of_odd _ _ (⟨1, rfl⟩ : Odd 3)]; ext k
    have hk := Nat.mod_lt k (by omega : 0 < 3)
    change exPlateauRight2 (k % 3) = (![.two, .two, .one] : Fin 3 → Sym) ⟨k % 3, hk⟩
    interval_cases k % 3 <;> decide +revert
  obtain ⟨_, ha_b1, hb1_b2, _, _, hplat2⟩ :=
    symPlateau_of_plateauReturnTime_eq_natCast (by decide) (by decide) hw2 hret2
  rw [hL2] at ha_b1 hb1_b2 hplat2
  exact ⟨hw1, hw2, hev1, hod1, hplat1, hev2, hod2, hplat2, ssubset_iff_subset_not_subset.mpr
    ⟨omegaSpace_anti_left_mono_right (altLe_refl _) (altLe_of_altLt hb1_b2),
      fun hsub ↦ not_inAltIoo_zero_of_mem_omegaSpace (hsub hw1.2) ⟨ha_b1, hb1_b2⟩⟩⟩
/-- Concrete singleton-plateau example for `a = (112)^∞` and `b = 22 1^∞`. -/
theorem exSingletonSurvivorPlateau :
    IsWeakAdmissible exPlateauLeft exSingletonRight ∧
      shift 1 (shift 2 exSingletonRight) = shift 2 exSingletonRight ∧
      (∀ q : ℕ, 1 ≤ q → shift q exSingletonRight ≠ exSingletonRight) ∧
      evenSelfReturn exSingletonRight = ⊤ ∧ oddLeftArrival exPlateauLeft exSingletonRight = ⊤ ∧
      plateauReturnTime exPlateauLeft exSingletonRight = ⊤ ∧
      symPlateau exPlateauLeft exSingletonRight = {exSingletonRight} := by
  have ha_mem := exPlateauLeft_mem_omegaSpace_of_two_two (b := exSingletonRight) rfl rfl
  have hsh2 : shift 2 exSingletonRight = fun _ ↦ .one := by
    ext k; rw [shift_apply, Nat.add_comm 2 k]; rfl
  have hw : IsWeakAdmissible exPlateauLeft exSingletonRight := ⟨ha_mem, fun m ⟨h1, h2⟩ ↦ by
    by_cases hm2 : m < 2
    · interval_cases m
      · exact altLt_irrefl _ (by simpa using h2)
      · exact altLt_asymm h2 (altLt_at_one rfl (by decide))
    · have hsh : shift m exSingletonRight = fun _ ↦ .one := by
        rw [shift_ge_eq (not_lt.mp hm2), hsh2]; rfl
      rw [hsh] at h1; exact altLt_asymm h1 (altLt_at_two (by decide) (by decide) (by decide))⟩
  have hnper : ∀ q : ℕ, 1 ≤ q → shift q exSingletonRight ≠ exSingletonRight := fun q _ hper ↦ by
    by_cases hq : q = 1
    · subst hq; cases congr_fun hper 1
    · have h0 : shift q exSingletonRight 0 = .one := by
        rw [shift_ge_eq (by omega : 2 ≤ q), hsh2]; rfl
      cases h0.symm.trans (congr_fun hper 0)
  have hev := evenSelfReturn_eq_top_iff.mpr fun r hr1 _ ↦ hnper r hr1
  have hod : oddLeftArrival exPlateauLeft exSingletonRight = ⊤ := oddLeftArrival_eq_top_iff.mpr
    fun r ⟨j, hrj⟩ hsh ↦ by
      subst hrj; cases j with
      | zero => have := congr_fun hsh 0; revert this; decide
      | succ j =>
        have h2 : shift (2 * (j + 1) + 1) exSingletonRight 2 = .one := by
          rw [shift_ge_eq (by omega : 2 ≤ 2 * (j + 1) + 1), hsh2]; rfl
        cases h2.symm.trans ((congr_fun hsh 2).trans (by decide : exPlateauLeft 2 = .two))
  have hret : plateauReturnTime exPlateauLeft exSingletonRight = ⊤ := by
    rw [plateauReturnTime_def, hev, hod]; rfl
  exact ⟨hw, by rw [hsh2]; rfl, hnper, hev, hod, hret,
    (symPlateau_eq_singleton_iff_plateauReturnTime_eq_top (by decide) rfl hw).mpr hret⟩

end Papers.arxiv_2610_03327
