module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Lee Condrey, "Finite Configurations Cannot Generate a Constant Trace in Rule 30",
arXiv:2609.09431, https://arxiv.org/abs/2609.09431. Original paper copyright (c) 2026 David Lee
Condrey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2609_09431.Fibers

/-!
# Finite Configurations Cannot Generate a Constant Trace in Rule 30

This module proves that the zero configuration is the unique finite-support configuration with an
identically zero central trace, that nonzero finite-support configurations remain nonzero under
every forward Rule 30 iterate (via support-endpoint expansion `a - 1` and `b + 1`), and that no
column of the orbit of a nonzero finite-support configuration is eventually zero or eventually
constant.

## Main declarations

* `Dynamics.Rule30.step_support_endpoints`: for any nonzero `x ∈ ℱ`, letting `a = min(supp x)` and
  `b = max(supp x)`, one Rule 30 step places ones at `a - 1` and `b + 1`.
* `Dynamics.Rule30.step_ne_zeroConfig_of_finite`: if `x ∈ ℱ` is nonzero, then `step x` is nonzero.
* `Dynamics.Rule30.step_iterate_ne_zeroConfig_of_finite`: every forward iterate `step^[t] x` of a
  nonzero finite-support configuration `x` is nonzero.
* `Dynamics.Rule30.eq_zeroConfig_of_mem_finiteConfigs_of_trace_false`: every finite-support
  configuration with identically `false` central trace is `zeroConfig`.
* `Dynamics.Rule30.preimage_zeroTrace_inter_finiteConfigs`:
  `Tr⁻¹({fun _ ↦ false}) ∩ ℱ = {zeroConfig}` (first part of Corollary `\ref{cor:finite}`).
* `Dynamics.Rule30.not_eventually_zero_column`: no column of the orbit of a nonzero `x ∈ ℱ` is
  eventually `false` (second part of Corollary `\ref{cor:finite}`).
* `Dynamics.Rule30.not_eventually_constant_column`: no column of the orbit of a nonzero `x ∈ ℱ` is
  eventually constant (Corollary `\ref{cor:constant}`).
* `Dynamics.Rule30.not_mem_finiteConfigs_of_trace_true`: independent proof from Theorem
  `\ref{thm:onefiber}` that no finite-support configuration has an identically `true` central
  trace.

## Source correspondence

Corresponds to `zero-tail-note.tex`, Section 3:

- Corollary `\label{cor:finite}` (lines 279–289):
  `Dynamics.Rule30.step_support_endpoints`, `Dynamics.Rule30.step_iterate_ne_zeroConfig_of_finite`,
  `Dynamics.Rule30.preimage_zeroTrace_inter_finiteConfigs`,
  `Dynamics.Rule30.not_eventually_zero_column`.
- Corollary `\label{cor:constant}` (lines 302–313):
  `Dynamics.Rule30.not_eventually_constant_column`,
  `Dynamics.Rule30.not_mem_finiteConfigs_of_trace_true`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Dynamics.Rule30

/-! ### Support-endpoint expansion and non-extinction of finite orbits -/

/-- For a nonzero finite-support configuration `x`, letting `a` and `b` be the minimum and maximum
elements of `supp x`, one Rule 30 step places ones at both `a - 1` and `b + 1` (since Rule 30 maps
`001` and `100` to `1`). -/
theorem step_support_endpoints {x : ℤ → Bool} (hfin : IsFiniteSupport x) (hne : x ≠ zeroConfig) :
    ∃ a b : ℤ,
      (∀ i ∈ supp x, a ≤ i ∧ i ≤ b) ∧
      a ∈ supp x ∧ b ∈ supp x ∧
      step x (a - 1) = true ∧ step x (b + 1) = true := by
  have hne_supp : (supp x).Nonempty := (supp_nonempty_iff x).mpr hne
  let s : Finset ℤ := hfin.toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne_supp
    exact ⟨i, hfin.mem_toFinset.mpr hi⟩
  let a : ℤ := s.min' hs_ne
  let b : ℤ := s.max' hs_ne
  have ha_mem : a ∈ supp x := hfin.mem_toFinset.mp (Finset.min'_mem s hs_ne)
  have hb_mem : b ∈ supp x := hfin.mem_toFinset.mp (Finset.max'_mem s hs_ne)
  have hbounds : ∀ i ∈ supp x, a ≤ i ∧ i ≤ b := fun i hi ↦
    ⟨Finset.min'_le s i (hfin.mem_toFinset.mpr hi),
      Finset.le_max' s i (hfin.mem_toFinset.mpr hi)⟩
  have hbelow : ∀ j : ℤ, j < a → x j = false := by
    intro j hj
    by_contra h
    have htrue : x j = true := by cases hx : x j <;> simp_all
    have hle := (hbounds j htrue).1
    omega
  have habove : ∀ j : ℤ, b < j → x j = false := by
    intro j hj
    by_contra h
    have htrue : x j = true := by cases hx : x j <;> simp_all
    have hge := (hbounds j htrue).2
    omega
  refine ⟨a, b, hbounds, ha_mem, hb_mem, ?_, ?_⟩
  · rw [step_apply, hbelow (a - 1 - 1) (by omega), hbelow (a - 1) (by omega)]
    have ha1 : a - 1 + 1 = a := by omega
    rw [ha1, (mem_supp_iff x a).mp ha_mem]
    rfl
  · rw [step_apply, habove (b + 1) (by omega), habove (b + 1 + 1) (by omega)]
    have hb1 : b + 1 - 1 = b := by omega
    rw [hb1, (mem_supp_iff x b).mp hb_mem]
    rfl

/-- One Rule 30 step never annihilates a nonzero finite-support configuration. -/
theorem step_ne_zeroConfig_of_finite {x : ℤ → Bool} (hfin : IsFiniteSupport x)
    (hne : x ≠ zeroConfig) : step x ≠ zeroConfig := by
  obtain ⟨a, _, _, _, _, ha, _⟩ := step_support_endpoints hfin hne
  intro h
  have h0 := congrFun h (a - 1)
  rw [ha, zeroConfig_apply] at h0
  exact Bool.false_ne_true h0.symm

/-- Every forward Rule 30 iterate of a nonzero finite-support configuration is nonzero. -/
theorem step_iterate_ne_zeroConfig_of_finite {x : ℤ → Bool} (hfin : IsFiniteSupport x)
    (hne : x ≠ zeroConfig) (t : ℕ) : step^[t] x ≠ zeroConfig := by
  induction t with
  | zero => exact hne
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact step_ne_zeroConfig_of_finite (isFiniteSupport_step_iterate hfin t) ih

/-! ### Exclusion of finite zero-trace and eventually constant columns -/

/-- Every finite-support configuration with identically `false` central trace is `zeroConfig`. -/
theorem eq_zeroConfig_of_mem_finiteConfigs_of_trace_false {x : ℤ → Bool}
    (hx : x ∈ finiteConfigs) (htrace : ∀ t : ℕ, trace x t = false) :
    x = zeroConfig := by
  have hR0 : rightCoord x 0 = false := by
    simpa [rightCoord_apply, trace_apply] using htrace 0
  have hxEq : x = zeroFiberCompletion (rightCoord x) :=
    eq_zeroFiberCompletion_of_trace_false hR0 rfl htrace
  by_cases hex : ∃ j : ℕ, 1 ≤ j ∧ rightCoord x j = true
  · exfalso
    obtain ⟨j₀, hj₀1, hj₀true⟩ := hex
    rw [mem_finiteConfigs_iff, isFiniteSupport_iff] at hx
    have hinf : (supp x).Infinite := by
      have hsub : (fun k : ℕ ↦ -((2 * (j₀ + k) + 1 : ℕ) : ℤ)) '' Set.univ ⊆ supp x := by
        rintro _ ⟨k, _, rfl⟩
        rw [mem_supp_iff]
        have hL : leftCoord (zeroFiberCompletion (rightCoord x)) (2 * (j₀ + k) + 1) =
            prefixOr (rightCoord x) (2 * (j₀ + k) + 1) := by
          rw [leftCoord_zeroFiberCompletion hR0, zeroFiberLeft_odd]
        have hpre : prefixOr (rightCoord x) (2 * (j₀ + k) + 1) = true := by
          rw [prefixOr_eq_true_iff]
          exact ⟨j₀, hj₀1, by omega, hj₀true⟩
        have hval : zeroFiberCompletion (rightCoord x) (-((2 * (j₀ + k) + 1 : ℕ) : ℤ)) = true :=
          hL.trans hpre
        rw [hxEq]
        exact hval
      refine Set.Infinite.mono hsub (Set.infinite_univ.image ?_)
      intro a _ b _ hab
      dsimp only at hab
      omega
    exact hinf hx
  · push Not at hex
    have hpos : ∀ j : ℕ, 1 ≤ j → rightCoord x j = false := by
      intro j hj1
      have hne := hex j hj1
      cases hval : rightCoord x j with
      | false => rfl
      | true => exact absurd hval hne
    rw [hxEq]
    exact zeroFiberCompletion_eq_zeroConfig hR0 hpos

/-- Zero-trace finite-support characterization: `Tr⁻¹(0^ℕ) ∩ ℱ = {0}` — the identically zero
configuration is the only finite-support configuration whose central trace is identically `false`.
-/
theorem preimage_zeroTrace_inter_finiteConfigs :
    (trace ⁻¹' {(fun _ : ℕ ↦ false)}) ∩ finiteConfigs = {zeroConfig} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨htr, hfin⟩
    exact eq_zeroConfig_of_mem_finiteConfigs_of_trace_false hfin fun t ↦ congrFun htr t
  · rintro rfl
    exact ⟨funext fun t ↦ trace_zeroConfig t, isFiniteSupport_zeroConfig⟩

/-- No column of the Rule 30 orbit of a nonzero finite-support configuration `x ∈ ℱ` is eventually
`false`. -/
theorem not_eventually_zero_column {x : ℤ → Bool} (hx : x ∈ finiteConfigs)
    (hne : x ≠ zeroConfig) (k : ℤ) (T : ℕ) :
    ¬ ∀ t : ℕ, T ≤ t → (step^[t] x) k = false := by
  intro hall
  let y : ℤ → Bool := fun j ↦ (step^[T] x) (j + k)
  have hy_fin : y ∈ finiteConfigs :=
    isFiniteSupport_translate (isFiniteSupport_step_iterate hx T) k
  have hy_trace : ∀ s : ℕ, trace y s = false := by
    intro s
    rw [trace_translate, ← Function.iterate_add_apply]
    exact hall (s + T) (by omega)
  have hy_zero : y = zeroConfig :=
    eq_zeroConfig_of_mem_finiteConfigs_of_trace_false hy_fin hy_trace
  have hstepT_zero : step^[T] x = zeroConfig := by
    funext i
    have hi := congrFun hy_zero (i - k)
    have hadd : i - k + k = i := by omega
    simpa [y, hadd, zeroConfig_apply] using hi
  exact step_iterate_ne_zeroConfig_of_finite hx hne T hstepT_zero

/-- Direct proof from the universal all-one checkerboard that no finite-support configuration has
an identically `true` central trace (since the forced left half has ones at every positive even
depth). -/
theorem not_mem_finiteConfigs_of_trace_true {x : ℤ → Bool} (hx : x ∈ finiteConfigs) :
    ¬ ∀ t : ℕ, trace x t = true := by
  intro htrace
  have hR0 : rightCoord x 0 = true := by
    simpa [rightCoord_apply, trace_apply] using htrace 0
  have hxEq : x = oneFiberCompletion (rightCoord x) :=
    eq_oneFiberCompletion_of_trace_true hR0 rfl htrace
  rw [mem_finiteConfigs_iff, isFiniteSupport_iff] at hx
  have hinf : (supp x).Infinite := by
    have hsub : (fun k : ℕ ↦ -((2 * (k + 1) : ℕ) : ℤ)) '' Set.univ ⊆ supp x := by
      rintro _ ⟨k, _, rfl⟩
      rw [mem_supp_iff, hxEq]
      have hL := leftCoord_oneFiberCompletion_of_pos (rightCoord x) (j := 2 * (k + 1)) (by omega)
      have hev : Even (2 * (k + 1)) := ⟨k + 1, by omega⟩
      have htrue : oneFiberLeft (2 * (k + 1)) = true :=
        (oneFiberLeft_eq_true_iff _).mpr ⟨by omega, hev⟩
      exact hL.trans htrue
    refine Set.Infinite.mono hsub (Set.infinite_univ.image ?_)
    intro a _ b _ hab
    dsimp only at hab
    omega
  exact hinf hx

/-- No column of the Rule 30 orbit of a nonzero finite-support configuration `x ∈ ℱ` is eventually
constant (either eventually `false` or eventually `true`). -/
theorem not_eventually_constant_column {x : ℤ → Bool} (hx : x ∈ finiteConfigs)
    (hne : x ≠ zeroConfig) (k : ℤ) (c : Bool) (T : ℕ) :
    ¬ ∀ t : ℕ, T ≤ t → (step^[t] x) k = c := by
  cases c with
  | false =>
    exact not_eventually_zero_column hx hne k T
  | true =>
    intro hall
    have hleft_zero : ∀ t : ℕ, T ≤ t → (step^[t] x) (k - 1) = false := by
      intro t ht
      have hct : (step^[t] x) k = true := hall t ht
      have hct1 : (step^[t + 1] x) k = true := hall (t + 1) (by omega)
      rw [Function.iterate_succ_apply', step_apply, hct] at hct1
      cases hl : (step^[t] x) (k - 1) with
      | false => rfl
      | true => simp [hl] at hct1
    exact not_eventually_zero_column hx hne (k - 1) T hleft_zero

end Dynamics.Rule30
