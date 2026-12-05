module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Claudon, Alexis Lucas, Jean-Philip
   Piquemal, César Feniou, Julien Zylberman, "Logarithmic-depth quantum state preparation of
   polynomials", arXiv:2603.16527, https://arxiv.org/abs/2603.16527. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16527.SelectSPUE
public import Papers.arxiv_2603_16527.ExactOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine and Linear SPUE Circuits (`U_aff` and `U_linear`)

This module formalizes Corollary `cor:spue_zero` (`main.tex` lines 901–911) and Formal Theorem
`the:formal_xketxbrax` (`main.tex` lines 915–926) of `arXiv:2603.16527`, together with the
generic circuit constructors `exists_spue_aff_from_prep` and `exists_spue_linear_from_prep`
reused in Appendix B.4 amplitude amplification:

* `exists_spue_aff_from_prep`, `cor_spue_zero`: log-depth, linear-size SPUE `(Ψ_n† S_n Ψ_n, |0⟩)`
  of `1 - 2 p_n L_n`.
* `plusZeroState`, `prop_ctrlNegSelectOp`: log-depth controlled negative selection operator.
* `exists_spue_linear_from_prep`, `thm_formal_linear_spue`: log-depth, linear-size SPUEs of
  `p_n L_n` projected on `|+⟩|0⟩` and (via `H ⊗ 1`) on `|0⟩`, yielding a block-encoding of `L_n`
  with normalization `1 / p_n ∈ [3 / 2, 3]`.
-/

open Cslib.Quantum

namespace Papers.arxiv_2603_16527

public section

/-- Generic affine SPUE constructor: given any `Ψ : LayeredCircuit ((n + 1) + k)` preparing
`withZeroAnc (√p |β_n⟩|1⟩ + √(1 - p) |γ⟩|0⟩) k`, builds a Hermitian unitary circuit
`U = Ψ† S_n Ψ` on `(((n + 1) + k) + n) + n` qubits realizing an isometric SPUE of `1 - 2 p L_n`
projected onto `|0⟩`. -/
theorem exists_spue_aff_from_prep {n k : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {γ : Qubits n} (hγ : ‖γ‖ = 1) (Ψ : LayeredCircuit ((n + 1) + k))
    (hΨ : Ψ.eval (zeroKet ((n + 1) + k)) =
      withZeroAnc (((Real.sqrt p : ℝ) : ℂ) • withFlag (betaState n) true +
        ((Real.sqrt (1 - p) : ℝ) : ℂ) • withFlag γ false) k) :
    let a := ((n + 1) + k) + n
    ∃ U : LayeredCircuit (a + n),
      U.depth ≤ 2 * Ψ.depth + 2 * Nat.clog 2 (n + 1) + 1 ∧
      U.size = 2 * Ψ.size + 3 * n ∧
      IsIsoSPUE U.toCLM (stateProjIso (zeroKet a))
        (1 - ((2 * p : ℝ) : ℂ) • matrixToCLM (linearOp n)) := by
  intro a
  rcases prop_selectOp n with ⟨CS, hCSd, hCSs, hCSadj, hCSrun⟩
  let eS : Fin ((2 * n + 1) + n) ↪ Fin (a + n) :=
    ⟨fun q =>
      if h1 : q.val < n + 1 then ⟨q.val, by dsimp [a]; omega⟩
      else if h2 : q.val < 2 * n + 1 then
        ⟨(n + 1 + k) + (q.val - (n + 1)), by dsimp [a]; omega⟩
      else ⟨a + (q.val - (2 * n + 1)), by dsimp [a]; omega⟩,
     by
      intro x y hxy
      have hv := congrArg Fin.val hxy
      dsimp only at hv
      split_ifs at hv <;> apply Fin.ext <;> dsimp only [a] at hv <;> omega⟩
  let CS' : LayeredCircuit (a + n) := CS.mapWires eS
  let Ψa : LayeredCircuit a := Ψ.mapWires (Fin.castAddEmb n)
  let Ψ' : LayeredCircuit (a + n) := Ψa.mapWires (Fin.castAddEmb n)
  let U : LayeredCircuit (a + n) := (Ψ'.append CS').append Ψ'.adjoint
  have hCS'_adj : ContinuousLinearMap.adjoint CS'.toCLM = CS'.toCLM :=
    LayeredCircuit.toCLM_mapWires_adjoint_self eS CS hCSadj
  let ψ : Qubits (n + 1) :=
    ((Real.sqrt p : ℝ) : ℂ) • withFlag (betaState n) true +
    ((Real.sqrt (1 - p) : ℝ) : ℂ) • withFlag γ false
  let φ : Qubits a := withZeroAnc (withZeroAnc ψ k) n
  have hΨa : Ψa.eval (zeroKet a) = φ := by
    have h1 := mapWires_castAdd_stateProjIso (a := (n + 1) + k) (n := n)
      Ψ (zeroKet ((n + 1) + k)) (zeroKet n)
    have hz : stateProjIso (zeroKet ((n + 1) + k)) (zeroKet n) = zeroKet a := by
      rw [zeroKet_eq_ket, zeroKet_eq_ket, zeroKet_eq_ket, stateProjIso_ket]
      congr 1; ext q
      by_cases hq : q.val < (n + 1) + k
      · have : q = Fin.castAdd n ⟨q.val, hq⟩ := Fin.ext rfl
        rw [this, Fin.append_left]
      · have : q = Fin.natAdd ((n + 1) + k) ⟨q.val - ((n + 1) + k), by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [this, Fin.append_right]
    rw [hz, hΨ] at h1
    change Ψa.eval (zeroKet a) = φ
    rw [← LayeredCircuit.toCLM_apply, h1]
    ext y
    rw [stateProjIso_apply, zeroKet_eq_ket, ket_apply]
    simp only [φ, withZeroAnc_apply]
    have hiff : (fun j : Fin n => y (Fin.natAdd ((n + 1) + k) j)) = (fun _ => false) ↔
        ∀ j : Fin n, y ⟨(n + 1) + k + j.val, by omega⟩ = false := by
      constructor
      · intro h j; exact congrFun h j
      · intro h; ext j; exact h j
    by_cases hj : ∀ j : Fin n, y ⟨(n + 1) + k + j.val, by omega⟩ = false
    · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj, mul_one]; rfl
    · rw [ite_eq_right (mt hiff.mp hj), ite_eq_right hj, mul_zero]
  have hnorm_φ : ‖φ‖ = 1 := by
    rw [← hΨa, LinearIsometryEquiv.norm_map, norm_zeroKet]
  have hSPUE_CS' : IsIsoSPUE CS'.toCLM (stateProjIso φ)
      (1 - ((2 * p : ℝ) : ℂ) • matrixToCLM (linearOp n)) := by
    have hbase := isIsoSPUE_selectOp_flagged hn hp0 hp1 hγ
    refine ⟨⟨⟨CS'.toCLM_mem_unitary, isPartialIsometry_stateProjIso hnorm_φ,
      isPartialIsometry_stateProjIso hnorm_φ, ?_⟩, hCS'_adj⟩,
      adjoint_stateProjIso_comp_self hnorm_φ⟩
    rw [← hbase.1.1.2.2.2]
    apply clm_ext_inner_ket
    intro y x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    have hCS'_ket : ∀ (u : Fin a → Bool),
        (∀ j : Fin n, u ⟨(n + 1) + k + j.val, by dsimp [a]; omega⟩ = false) →
        CS'.toCLM (ket (Fin.append u x)) =
          selectPhase n (Fin.append (fun i : Fin (n + 1) => u ⟨i.val, by dsimp [a]; omega⟩) x) •
            ket (Fin.append u x) := by
      intro u hfan
      let s := Fin.append u x
      have heS : ∀ q : Fin ((2 * n + 1) + n), eS q =
          if h1 : q.val < n + 1 then ⟨q.val, by dsimp [a]; omega⟩
          else if h2 : q.val < 2 * n + 1 then ⟨(n + 1) + k + (q.val - (n + 1)), by dsimp [a]; omega⟩
          else ⟨a + (q.val - (2 * n + 1)), by dsimp [a]; omega⟩ := fun _ => rfl
      have hse_anc : ∀ j : Fin n, (s ∘ eS) ⟨n + 1 + j.val, by omega⟩ = false := by
        intro j
        have he : eS ⟨n + 1 + j.val, by omega⟩ =
            Fin.castAdd n ⟨(n + 1) + k + j.val, by dsimp [a]; omega⟩ := by
          apply Fin.ext
          rw [heS, dite_eq_right (by simp; omega), dite_eq_left (by simp; omega)]
          simp
        simp only [Function.comp_apply, he, s, Fin.append_left]
        exact hfan j
      have hCSs := hCSrun (s ∘ eS) hse_anc
      have hphase_eq : selectPhase n (fun q =>
          if h : q.val < n + 1 then (s ∘ eS) ⟨q.val, by omega⟩
          else (s ∘ eS) ⟨2 * n + 1 + (q.val - (n + 1)), by omega⟩) =
          selectPhase n (Fin.append (fun i : Fin (n + 1) => u ⟨i.val, by dsimp [a]; omega⟩) x) := by
        congr 1; ext q
        by_cases hq : q.val < n + 1
        · rw [dite_eq_left hq]
          have he : eS ⟨q.val, by omega⟩ = Fin.castAdd n ⟨q.val, by dsimp [a]; omega⟩ := by
            apply Fin.ext
            rw [heS, dite_eq_left hq]; rfl
          have hq' : q = Fin.castAdd n ⟨q.val, hq⟩ := Fin.ext rfl
          simp only [Function.comp_apply, he, s, Fin.append_left]
          conv_rhs => rw [hq', Fin.append_left]
        · rw [dite_eq_right hq]
          have he : eS ⟨2 * n + 1 + (q.val - (n + 1)), by omega⟩ =
              Fin.natAdd a ⟨q.val - (n + 1), by omega⟩ := by
            apply Fin.ext
            rw [heS, dite_eq_right (by simp; omega), dite_eq_right (by simp; omega)]
            simp
          have hq' : q = Fin.natAdd (n + 1) ⟨q.val - (n + 1), by omega⟩ :=
            Fin.ext (by simp; omega)
          simp only [Function.comp_apply, he, s, Fin.append_right]
          conv_rhs => rw [hq', Fin.append_right]
      ext w
      rw [LayeredCircuit.toCLM_apply, LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires,
        PiLp.smul_apply, smul_eq_mul, ket_apply]
      have hmat : ∀ z : Fin ((2 * n + 1) + n) → Bool,
          (CS.matrix : Matrix _ _ ℂ) z (s ∘ eS) =
            if z = s ∘ eS then
              selectPhase n (Fin.append (fun i : Fin (n + 1) => u ⟨i.val, by dsimp [a]; omega⟩) x)
            else 0 := by
        intro z
        have := congrArg (fun v : Qubits _ => v.ofLp z) hCSs
        rw [LayeredCircuit.eval_ket_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
          hphase_eq] at this
        simpa [mul_ite] using this
      by_cases hws : w = s
      · subst hws
        rw [ite_eq_left (by intro q _; rfl : AgreeOff eS s s), hmat (s ∘ eS),
          ite_eq_left rfl, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right hws, mul_zero]
        by_cases ha : AgreeOff eS w s
        · rw [ite_eq_left ha, hmat (w ∘ eS)]
          have hne : w ∘ eS ≠ s ∘ eS := fun hcomp => hws <| by
            ext q
            by_cases hq : ∃ i, eS i = q
            · rcases hq with ⟨i, rfl⟩; exact congrFun hcomp i
            · exact ha q (fun i hi => hq ⟨i, hi⟩)
          rw [ite_eq_right hne]
        · rw [ite_eq_right ha]
    let padA : (Fin (n + 1) → Bool) → (Fin a → Bool) := fun v q =>
      if h : q.val < n + 1 then v ⟨q.val, h⟩ else false
    have hφ_exp : ∀ z : Fin n → Bool,
        stateProjIso φ (ket z) =
          ∑ v : Fin (n + 1) → Bool, ψ.ofLp v • ket (Fin.append (padA v) z) := by
      intro z; ext w
      rw [stateProjIso_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
      let u0 : Fin a → Bool := fun i => w (Fin.castAdd n i)
      let v0 : Fin (n + 1) → Bool := fun i => u0 ⟨i.val, by dsimp [a]; omega⟩
      have hφ_u0 : φ.ofLp u0 =
          if ∀ i : Fin (k + n), u0 ⟨n + 1 + i.val, by dsimp [a]; omega⟩ = false then
            ψ.ofLp v0
          else 0 := by
        simp only [φ, withZeroAnc_apply]
        change (if ∀ j : Fin n, u0 ⟨(n + 1) + k + j.val, by dsimp [a]; omega⟩ = false then
            if ∀ j : Fin k, u0 ⟨(n + 1) + j.val, by dsimp [a]; omega⟩ = false then
              ψ.ofLp v0 else 0 else 0) = _
        by_cases h1 : ∀ j : Fin n, u0 ⟨(n + 1) + k + j.val, by dsimp [a]; omega⟩ = false
        · rw [ite_eq_left h1]
          by_cases h2 : ∀ j : Fin k, u0 ⟨(n + 1) + j.val, by dsimp [a]; omega⟩ = false
          · rw [ite_eq_left h2]
            have hall : ∀ i : Fin (k + n),
                u0 ⟨n + 1 + i.val, by dsimp [a]; omega⟩ = false := by
              intro i
              by_cases hik : i.val < k
              · exact h2 ⟨i.val, hik⟩
              · have := h1 ⟨i.val - k, by omega⟩
                have heq : (⟨n + 1 + i.val, by dsimp [a]; omega⟩ : Fin a) =
                    ⟨(n + 1) + k + (i.val - k), by dsimp [a]; omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [heq]; exact this
            rw [ite_eq_left hall]
          · rw [ite_eq_right h2]
            have hnot : ¬∀ i : Fin (k + n),
                u0 ⟨n + 1 + i.val, by dsimp [a]; omega⟩ = false := by
              intro hall; apply h2; intro j; exact hall ⟨j.val, by omega⟩
            rw [ite_eq_right hnot]
        · rw [ite_eq_right h1]
          have hnot : ¬∀ i : Fin (k + n),
              u0 ⟨n + 1 + i.val, by dsimp [a]; omega⟩ = false := by
            intro hall; apply h1; intro j
            have := hall ⟨k + j.val, by omega⟩
            have heq : (⟨(n + 1) + k + j.val, by dsimp [a]; omega⟩ : Fin a) =
                ⟨n + 1 + (k + j.val), by dsimp [a]; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [heq]; exact this
          rw [ite_eq_right hnot]
      change φ.ofLp u0 * (if (fun j : Fin n => w (Fin.natAdd a j)) = z then 1 else 0) = _
      rw [hφ_u0]
      by_cases hcond : (∀ i : Fin (k + n), u0 ⟨n + 1 + i.val, by dsimp [a]; omega⟩ = false) ∧
          (fun j : Fin n => w (Fin.natAdd a j)) = z
      · rcases hcond with ⟨hzeros, hz⟩
        rw [ite_eq_left hzeros, ite_eq_left hz, mul_one, Finset.sum_eq_single v0]
        · have hw : w = Fin.append (padA v0) z := by
            apply (splitBitsEquiv a n).injective
            apply Prod.ext
            · ext q
              simp only [splitBitsEquiv_apply, Fin.append_left]
              dsimp only [padA]
              by_cases hq : q.val < n + 1
              · rw [dite_eq_left hq]
              · rw [dite_eq_right hq]
                have := hzeros ⟨q.val - (n + 1), by dsimp [a] at q; omega⟩
                have hqeq : (⟨n + 1 + (q.val - (n + 1)), by dsimp [a]; omega⟩ : Fin a) = q :=
                  Fin.ext (by dsimp only; omega)
                simpa [hqeq, u0] using this
            · ext j
              simp only [splitBitsEquiv_apply, Fin.append_right]
              exact congrFun hz j
          rw [ite_eq_left hw, mul_one]
        · intro v _ hvne
          have hne : w ≠ Fin.append (padA v) z := fun h => hvne <| by
            ext i
            have := congrFun h (Fin.castAdd n ⟨i.val, by dsimp [a]; omega⟩)
            simp only [Fin.append_left, padA, show i.val < n + 1 from i.isLt, dite_true] at this
            exact this.symm
          rw [ite_eq_right hne, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ v0)).elim
      · have hL0 : (if ∀ i : Fin (k + n), u0 ⟨n + 1 + i.val, by dsimp [a]; omega⟩ = false then
            ψ.ofLp v0 else 0) *
            (if (fun j : Fin n => w (Fin.natAdd a j)) = z then 1 else 0) = 0 := by
          by_cases h1 : ∀ i : Fin (k + n), u0 ⟨n + 1 + i.val, by dsimp [a]; omega⟩ = false
          · have h2 : (fun j : Fin n => w (Fin.natAdd a j)) ≠ z := fun h2 => hcond ⟨h1, h2⟩
            rw [ite_eq_right h2, mul_zero]
          · rw [ite_eq_right h1, zero_mul]
        rw [hL0]
        symm; apply Finset.sum_eq_zero; intro v _
        have hne : w ≠ Fin.append (padA v) z := fun hw => hcond <| by
          refine ⟨fun i => ?_, funext fun j => ?_⟩
          · simp only [u0, hw, Fin.append_left, padA,
              show ¬(n + 1 + i.val < n + 1) by omega, dite_false]
          · simp only [hw, Fin.append_right]
        rw [ite_eq_right hne, mul_zero]
    have hψ_exp : ∀ z : Fin n → Bool,
        stateProjIso ψ (ket z) = ∑ v : Fin (n + 1) → Bool, ψ.ofLp v • ket (Fin.append v z) := by
      intro z; ext w
      rw [stateProjIso_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
      let v0 : Fin (n + 1) → Bool := fun i => w (Fin.castAdd n i)
      by_cases hz : (fun j : Fin n => w (Fin.natAdd (n + 1) j)) = z
      · rw [ite_eq_left hz, mul_one, Finset.sum_eq_single v0]
        · have hw : w = Fin.append v0 z := by
            apply (splitBitsEquiv (n + 1) n).injective
            exact Prod.ext
              (funext fun i => by simp only [splitBitsEquiv_apply, v0, Fin.append_left])
              (funext fun j => by
                simp only [splitBitsEquiv_apply, Fin.append_right]
                exact congrFun hz j)
          rw [ite_eq_left hw, mul_one]
        · intro v _ hvne
          have hne : w ≠ Fin.append v z := fun h => hvne <| by
            ext i; have := congrFun h (Fin.castAdd n i); simpa [v0, Fin.append_left] using this.symm
          rw [ite_eq_right hne, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ v0)).elim
      · rw [ite_eq_right hz, mul_zero]
        symm; apply Finset.sum_eq_zero; intro v _
        have hne : w ≠ Fin.append v z := fun h => hz <| by
          ext j; have := congrFun h (Fin.natAdd (n + 1) j); simpa [Fin.append_right] using this
        rw [ite_eq_right hne, mul_zero]
    rw [hφ_exp y, hφ_exp x, hψ_exp y, hψ_exp x, map_sum, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    have hfan2 : ∀ j : Fin n, padA v₂ ⟨(n + 1) + k + j.val, by dsimp [a]; omega⟩ = false := by
      intro j; dsimp only [padA]; rw [dite_eq_right (by omega)]
    have hv2_eq : (fun i : Fin (n + 1) => padA v₂ ⟨i.val, by dsimp [a]; omega⟩) = v₂ := by
      ext i; dsimp only [padA]; rw [dite_eq_left i.isLt]
    rw [map_smul, map_smul, hCS'_ket (padA v₂) hfan2, hv2_eq, selectOp_ket,
      smul_smul, smul_smul, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    congr 2
    have hiff : Fin.append (padA v₁) y = Fin.append (padA v₂) x ↔
        Fin.append v₁ y = Fin.append v₂ x := by
      constructor
      · intro h
        have h1 : padA v₁ = padA v₂ := funext fun q => by
          have := congrFun h (Fin.castAdd n q); simpa [Fin.append_left] using this
        have h2 : y = x := funext fun j => by
          have := congrFun h (Fin.natAdd a j); simpa [Fin.append_right] using this
        have hv : v₁ = v₂ := funext fun i => by
          have := congrFun h1 ⟨i.val, by dsimp [a]; omega⟩
          dsimp only [padA] at this
          rwa [dite_eq_left i.isLt, dite_eq_left i.isLt] at this
        rw [hv, h2]
      · intro h
        have hv : v₁ = v₂ := funext fun i => by
          have := congrFun h (Fin.castAdd n i); simpa [Fin.append_left] using this
        have h2 : y = x := funext fun j => by
          have := congrFun h (Fin.natAdd (n + 1) j); simpa [Fin.append_right] using this
        rw [hv, h2]
    have hinner_ket : ∀ {m : ℕ} (a₁ a₂ : Fin m → Bool),
        inner ℂ (ket a₁) (ket a₂) = if a₁ = a₂ then 1 else 0 := by
      intro m a₁ a₂
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      by_cases h : a₁ = a₂
      · subst h; rw [ite_eq_left rfl, Finset.sum_eq_single a₁]
        · simp [ket_apply]
        · intro z _ hz; simp [ket_apply, hz]
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero; intro z _
        by_cases hz : z = a₁
        · subst hz; simp [ket_apply, h]
        · simp [ket_apply, hz]
    rw [hinner_ket, hinner_ket]
    simp [hiff]
  refine ⟨U, ?_, ?_, ?_⟩
  · simp only [U, Ψ', Ψa, CS', LayeredCircuit.depth_append, LayeredCircuit.depth_adjoint,
      LayeredCircuit.depth_mapWires]; omega
  · simp only [U, Ψ', Ψa, CS', LayeredCircuit.size_append, LayeredCircuit.size_adjoint,
      LayeredCircuit.size_mapWires]; omega
  · have hU_eq : U.toCLM = ContinuousLinearMap.adjoint Ψ'.toCLM ∘L CS'.toCLM ∘L Ψ'.toCLM := by
      simp [U, LayeredCircuit.toCLM_append, LayeredCircuit.toCLM_adjoint]
    rw [hU_eq]
    exact isIsoSPUE_conj_prep hSPUE_CS' Ψa hΨa

/-- **Corollary `cor:spue_zero` (`main.tex` lines 901–911)**:
`((Ψ_n† S_n Ψ_n), |0⟩)` is an isometric SPUE of `1 - 2 p_n L_n`, implemented in logarithmic depth
`≤ 340 * Nat.clog 2 n + 2 * Nat.clog 2 (n + 1) + 293` and linear size `≤ 225 * n + 200` using
`2 * n + 3` ancilla qubits. -/
theorem cor_spue_zero {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : LayeredCircuit ((2 * n + 3) + n),
      U.depth ≤ 340 * Nat.clog 2 n + 2 * Nat.clog 2 (n + 1) + 293 ∧
      U.size ≤ 225 * n + 200 ∧
      IsIsoSPUE U.toCLM (stateProjIso (zeroKet (2 * n + 3)))
        (1 - ((2 * overlapProb n : ℝ) : ℂ) • matrixToCLM (linearOp n)) := by
  rcases cor_circuitPsi n hn with ⟨Ψ, hΨd, hΨs, hΨeval⟩
  have hp0 : 0 ≤ overlapProb n := overlapProb_nonneg n
  have hp1 : overlapProb n ≤ 1 := by linarith [overlapProb_le_two_thirds hn]
  have hΨ' : Ψ.eval (zeroKet ((n + 1) + 2)) =
      withZeroAnc (((Real.sqrt (overlapProb n) : ℝ) : ℂ) • withFlag (betaState n) true +
        ((Real.sqrt (1 - overlapProb n) : ℝ) : ℂ) • withFlag (gammaState n) false) 2 := by
    rw [zeroKet_eq_ket, ← psiState_eq hn]; exact hΨeval
  rcases exists_spue_aff_from_prep (k := 2) hn hp0 hp1 (norm_gammaState hn) Ψ hΨ' with
    ⟨U, hUd, hUs, hSPUE⟩
  exact exists_spue_castAnc (by omega) ⟨U, by omega, by omega, hSPUE⟩

/-! ### Controlled Selection and Linear Block-Encoding (`the:formal_xketxbrax`) -/

/-- State `|+⟩|0^a⟩` on `1 + a` qubits (wire `0` in `|+⟩`, wires `1..a` in `|0⟩`). -/
noncomputable def plusZeroState (a : ℕ) : Qubits (1 + a) :=
  (LayeredCircuit.single (placed1 Gate.hadamard (0 : Fin (1 + a))) (by simp)).eval
    (zeroKet (1 + a))

/-- `‖plusZeroState a‖ = 1`. -/
@[simp] theorem norm_plusZeroState (a : ℕ) : ‖plusZeroState a‖ = 1 := by
  unfold plusZeroState; rw [LinearIsometryEquiv.norm_map, norm_zeroKet]

/-- Action of `placed1 Gate.hadamard 0` on `zeroKet (1 + a)` gives `1/√2` on `|0, 0^a⟩` and
`|1, 0^a⟩`. -/
theorem plusZeroState_apply (a : ℕ) (u : Fin (1 + a) → Bool) :
    (plusZeroState a).ofLp u =
      if ∀ j : Fin a, u ⟨1 + j.val, by omega⟩ = false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  unfold plusZeroState
  rw [zeroKet_eq_ket, LayeredCircuit.eval_single, PlacedGate.eval_ket_apply,
    placed1_matrix_apply, Gate.hadamard_apply]
  have hiff : (∀ j : Fin (1 + a), j ≠ 0 → u j = false) ↔
      ∀ j : Fin a, u ⟨1 + j.val, by omega⟩ = false := by
    constructor
    · intro h j
      exact h ⟨1 + j.val, by omega⟩ (by simp [Fin.ext_iff])
    · intro h j hj
      have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      have hjeq : j = ⟨1 + (j.val - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hjeq]; exact h ⟨j.val - 1, by omega⟩
  by_cases hj : ∀ j : Fin a, u ⟨1 + j.val, by omega⟩ = false
  · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj]
    cases hu0 : u 0 <;> simp
  · rw [ite_eq_right (mt hiff.mp hj), ite_eq_right hj]

/-- Controlled negative selection `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ (-S_n)` on `(1 + (2n + 1)) + n` qubits
in logarithmic depth `≤ 2 * Nat.clog 2 n + 4` and linear size `= 3 * n + 1` (using `n` zeroed
fanout ancillae, where wire `0` is the outer control, wires `1..n` are control register,
wire `n + 1` is flag, wires `n + 2 .. 2n + 1` are fanout ancillae, wires `2n + 2 .. 3n + 1`
are target). -/
theorem prop_ctrlNegSelectOp {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : LayeredCircuit ((2 * n + 2) + n),
      C.depth ≤ 2 * Nat.clog 2 n + 4 ∧
      C.size = 3 * n + 1 ∧
      ContinuousLinearMap.adjoint C.toCLM = C.toCLM ∧
      ∀ s : Fin ((2 * n + 2) + n) → Bool,
        (∀ j : Fin n, s ⟨n + 2 + j.val, by omega⟩ = false) →
        C.eval (ket s) =
          (if s ⟨0, by omega⟩ then
            -selectPhase n (fun q =>
              if h : q.val < n + 1 then s ⟨1 + q.val, by omega⟩
              else s ⟨2 * n + 2 + (q.val - (n + 1)), by omega⟩)
          else 1) • ket s := by
  let c0 : Fin ((2 * n + 2) + n) := ⟨0, by omega⟩
  let fl : Fin ((2 * n + 2) + n) := ⟨n + 1, by omega⟩
  let a0 : Fin ((2 * n + 2) + n) := ⟨n + 2, by omega⟩
  have hc0_fl : c0 ≠ fl := fun h => by have := congrArg Fin.val h; simp [c0, fl] at this
  have hc0_a0 : c0 ≠ a0 := fun h => by have := congrArg Fin.val h; simp [c0, a0] at this
  have hfl_a0 : fl ≠ a0 := fun h => by have := congrArg Fin.val h; simp [fl, a0] at this
  let tof : ClassicalCircuit ((2 * n + 2) + n) :=
    ClassicalCircuit.single (.toffoli c0 fl a0 hc0_fl hc0_a0 hfl_a0)
  let restAncs : List (Fin ((2 * n + 2) + n)) :=
    (List.finRange (n - 1)).map fun j => ⟨n + 3 + j.val, by omega⟩
  have hrest_len : restAncs.length = n - 1 := by simp [restAncs]
  have hnd : (a0 :: restAncs).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hm
      rcases List.mem_map.mp hm with ⟨j, _, hj⟩
      have := congrArg Fin.val hj; simp [a0] at this; omega
    · exact (List.nodup_finRange (n - 1)).map fun i j hij =>
        Fin.ext (by have := congrArg Fin.val hij; simp at this; omega)
  rcases exists_fanoutTree a0 restAncs hnd with ⟨F, hFd, hFs, _, hFt, hFrun⟩
  let Prep := tof.append F
  let a : Fin n → Fin ((2 * n + 2) + n) := fun j => ⟨n + 2 + j.val, by omega⟩
  let c : Fin n → Fin ((2 * n + 2) + n) := fun j => ⟨1 + j.val, by omega⟩
  let t : Fin n → Fin ((2 * n + 2) + n) := fun j => ⟨2 * n + 2 + j.val, by omega⟩
  have hdisj : ∀ j : Fin n, a j ≠ c j ∧ a j ≠ t j ∧ c j ≠ t j := fun j =>
    ⟨fun h => by have := congrArg Fin.val h; simp [a, c] at this,
     fun h => by have := congrArg Fin.val h; simp [a, t] at this; omega,
     fun h => by have := congrArg Fin.val h; simp [c, t] at this⟩
  have hpair : ∀ i j : Fin n, i ≠ j →
      a i ≠ a j ∧ a i ≠ c j ∧ a i ≠ t j ∧
      c i ≠ a j ∧ c i ≠ c j ∧ c i ≠ t j ∧
      t i ≠ a j ∧ t i ≠ c j ∧ t i ≠ t j := fun i j hij => by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact fun h => by have := congrArg Fin.val h; simp [a, c, t] at this; omega
  let Lccz := LayeredCircuit.ofLayer (cczLayerAux n a c t hdisj hpair)
  let Zgate := LayeredCircuit.single (placedZ c0) (by simp)
  let Core := (Prep.toLayeredCircuit.append Lccz).append Prep.reverse.toLayeredCircuit
  let C := Core.append Zgate
  have hLccz_eval : ∀ x : Fin ((2 * n + 2) + n) → Bool,
      Lccz.eval (ket x) =
        (∏ i : Fin n, if x (a i) && x (c i) && x (t i) then (-1 : ℂ) else 1) • ket x :=
    fun x => eval_cczLayerAux_ket n a c t hdisj hpair x
  have hCore_eval : ∀ x : Fin ((2 * n + 2) + n) → Bool,
      Core.eval (ket x) =
        (∏ i : Fin n,
          if Prep.run x (a i) && Prep.run x (c i) && Prep.run x (t i) then (-1 : ℂ) else 1) •
            ket x := by
    intro x
    simp only [Core, LayeredCircuit.eval_append, Prep.eval_toLayeredCircuit_ket]
    rw [hLccz_eval, map_smul, Prep.reverse.eval_toLayeredCircuit_ket, Prep.run_reverse_run]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp only [C, Core, Prep, tof, Lccz, Zgate, LayeredCircuit.depth_append,
      ClassicalCircuit.depth_toLayeredCircuit, ClassicalCircuit.depth_append,
      ClassicalCircuit.depth_single, LayeredCircuit.depth_ofLayer, LayeredCircuit.depth_single,
      ClassicalCircuit.depth_reverse]
    rw [hrest_len] at hFd
    have hcl : Nat.clog 2 (n - 1 + 1) = Nat.clog 2 n := by congr 1; omega
    rw [hcl] at hFd; omega
  · simp only [C, Core, Prep, tof, Lccz, Zgate, LayeredCircuit.size_append,
      ClassicalCircuit.size_toLayeredCircuit, ClassicalCircuit.size_append,
      ClassicalCircuit.size_single, LayeredCircuit.size_ofLayer, LayeredCircuit.size_single,
      ClassicalCircuit.size_reverse, cczLayerAux_gates_length]
    rw [hrest_len] at hFs; omega
  · apply LayeredCircuit.toCLM_selfAdjoint_of_involutive
    intro x
    simp only [C, Zgate, LayeredCircuit.eval_append, hCore_eval, map_smul,
      LayeredCircuit.eval_single, eval_placedZ_ket, smul_smul]
    set ph := ∏ i : Fin n,
      if Prep.run x (a i) && Prep.run x (c i) && Prep.run x (t i) then (-1 : ℂ) else 1
    have hph2 : ph * ph = 1 := by
      dsimp only [ph]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by split_ifs <;> ring
    have hz2 : (if x c0 then (-1 : ℂ) else 1) * (if x c0 then (-1 : ℂ) else 1) = 1 := by
      split_ifs <;> ring
    have htot : (ph * if x c0 then (-1 : ℂ) else 1) * (ph * if x c0 then (-1 : ℂ) else 1) = 1 := by
      linear_combination (if x c0 then (-1 : ℂ) else 1) ^ 2 * hph2 + hz2
    rw [htot, one_smul]
  · intro s hanc
    have hanc0 : s a0 = false := hanc ⟨0, hn⟩
    have hrest_zero : ∀ q ∈ restAncs, s q = false := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
      convert hanc ⟨1 + j.val, by omega⟩ using 2
      apply Fin.ext; simp; omega
    have htof : tof.run s = Function.update s a0 (s c0 && s fl) := by
      simp only [tof, ClassicalCircuit.run_single, ClassicalGate.step_toffoli, hanc0,
        Bool.false_xor]
    have ha0_not_rest : a0 ∉ restAncs := (List.nodup_cons.mp hnd).1
    have hPrep_run : Prep.run s = fun q =>
        if ∃ j : Fin n, q = a j then s c0 && s fl else s q := by
      simp only [Prep, ClassicalCircuit.run_append, htof]
      rw [hFrun (Function.update s a0 (s c0 && s fl)) (fun q hq => by
        rw [Function.update_of_ne (fun h => ha0_not_rest (by rwa [← h]))]
        exact hrest_zero q hq)]
      rw [Function.update_self]
      ext q
      by_cases hqa0 : q = a0
      · subst hqa0
        have hex : ∃ j : Fin n, a0 = a j := ⟨⟨0, hn⟩, by simp [a0, a]⟩
        rw [ite_eq_right ha0_not_rest, Function.update_self, ite_eq_left hex]
      · by_cases hqrest : q ∈ restAncs
        · rcases List.mem_map.mp hqrest with ⟨j, _, rfl⟩
          have hex : ∃ i : Fin n, (⟨n + 3 + j.val, by omega⟩ : Fin ((2 * n + 2) + n)) = a i :=
            ⟨⟨1 + j.val, by omega⟩, Fin.ext (by simp [a]; omega)⟩
          rw [ite_eq_left hqrest, ite_eq_left hex]
        · have hnex : ¬∃ i : Fin n, q = a i := by
            rintro ⟨i, rfl⟩
            cases hi : i.val with
            | zero => apply hqa0; apply Fin.ext; simp [a, a0, hi]
            | succ m =>
              apply hqrest
              refine List.mem_map.mpr ⟨⟨m, by omega⟩, List.mem_finRange _, ?_⟩
              apply Fin.ext; simp [a, hi]; omega
          rw [ite_eq_right hqrest, Function.update_of_ne hqa0, ite_eq_right hnex]
    simp only [C, Zgate, LayeredCircuit.eval_append, hCore_eval, map_smul,
      LayeredCircuit.eval_single, eval_placedZ_ket, smul_smul]
    congr 1
    rw [hPrep_run]
    have ha_ex : ∀ j : Fin n, ∃ i : Fin n, a j = a i := fun j => ⟨j, rfl⟩
    have hc_nex : ∀ j : Fin n, ¬∃ i : Fin n, c j = a i := by
      rintro j ⟨i, hi⟩; have := congrArg Fin.val hi; simp [c, a] at this; omega
    have ht_nex : ∀ j : Fin n, ¬∃ i : Fin n, t j = a i := by
      rintro j ⟨i, hi⟩; have := congrArg Fin.val hi; simp [t, a] at this; omega
    cases hc0 : s c0
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, Bool.false_and]
      apply Finset.prod_eq_one; intro j _
      simp [ha_ex j]
    · simp only [↓reduceIte, Bool.true_and]
      rw [selectPhase_apply]
      have hfl_eq : (if h : n < n + 1 then s ⟨1 + n, by omega⟩
          else s ⟨2 * n + 2 + (n - (n + 1)), by omega⟩) = s fl := by
        rw [dite_eq_left (by omega)]; congr 1; apply Fin.ext; simp [fl]; omega
      simp only [hfl_eq]
      cases hfl : s fl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : (∏ i : Fin n, if (if ∃ j, a i = a j then false else s (a i)) &&
            (if ∃ j, c i = a j then false else s (c i)) &&
            (if ∃ j, t i = a j then false else s (t i)) then (-1 : ℂ) else 1) = 1 :=
          Finset.prod_eq_one fun i _ => by simp [ha_ex i]
        rw [h1]; ring
      · simp only [↓reduceIte, mul_neg, mul_one]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hj1 : j.val < n + 1 := by omega
        have hj2 : ¬(n + 1 + j.val ≤ n) := by omega
        simp [ha_ex j, hc_nex j, ht_nex j, hj1, hj2, c, t]

/-- Wire embedding placing the `(2n + 2) + n`-qubit controlled-negated selection circuit inside
`(1 + (((n + 1) + k) + n)) + n` qubits (wire `0` = linear control, `1..n+1` = ctrl+flag,
`1 + (n + 1 + k)..` = `n` fanout ancillae, `(1 + a)..` = `n` target wires). -/
@[expose] def linearCnegEmb (n k : ℕ) :
    Fin ((2 * n + 2) + n) ↪ Fin ((1 + (((n + 1) + k) + n)) + n) :=
  ⟨fun q =>
    if h1 : q.val < n + 2 then ⟨q.val, by omega⟩
    else if h2 : q.val < 2 * n + 2 then
      ⟨1 + (n + 1 + k) + (q.val - (n + 2)), by omega⟩
    else ⟨(1 + (((n + 1) + k) + n)) + (q.val - (2 * n + 2)), by omega⟩,
   by
    intro x y hxy
    dsimp only at hxy
    have hv := congrArg Fin.val hxy
    split_ifs at hv <;> apply Fin.ext <;> dsimp only at hv <;> omega⟩

/-- Wire embedding placing the `((n + 1) + k)`-qubit state-preparation circuit `Ψ` on ancilla wires
`1 .. n + 1 + k` inside `1 + (((n + 1) + k) + n)` ancilla qubits. -/
@[expose] def linearPsiAncEmb (n k : ℕ) :
    Fin ((n + 1) + k) ↪ Fin (1 + (((n + 1) + k) + n)) :=
  ⟨fun q => ⟨1 + q.val, by omega⟩, fun x y h => Fin.ext (by
    have := congrArg Fin.val h; simp at this; omega)⟩

/-- Explicit linear SPUE construction from any state-preparation circuit `Ψ` and any
controlled-negated selection circuit `Cneg` satisfying `prop_ctrlNegSelectOp`. -/
theorem isIsoSPUE_linear_of_prep_cneg {n k : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {γ : Qubits n} (hγ : ‖γ‖ = 1) (Ψ : LayeredCircuit ((n + 1) + k))
    (hΨ : Ψ.eval (zeroKet ((n + 1) + k)) =
      withZeroAnc (((Real.sqrt p : ℝ) : ℂ) • withFlag (betaState n) true +
        ((Real.sqrt (1 - p) : ℝ) : ℂ) • withFlag γ false) k)
    (Cneg : LayeredCircuit ((2 * n + 2) + n))
    (hCadj : ContinuousLinearMap.adjoint Cneg.toCLM = Cneg.toCLM)
    (hCrun : ∀ s : Fin ((2 * n + 2) + n) → Bool,
      (∀ j : Fin n, s ⟨n + 2 + j.val, by omega⟩ = false) →
      Cneg.eval (ket s) =
        (if s ⟨0, by omega⟩ then
          -selectPhase n (fun q =>
            if h : q.val < n + 1 then s ⟨1 + q.val, by omega⟩
            else s ⟨2 * n + 2 + (q.val - (n + 1)), by omega⟩)
        else 1) • ket s) :
    let a := ((n + 1) + k) + n
    let Cneg' : LayeredCircuit ((1 + a) + n) := Cneg.mapWires (linearCnegEmb n k)
    let Ψ' : LayeredCircuit ((1 + a) + n) :=
      (Ψ.mapWires (linearPsiAncEmb n k)).mapWires (Fin.castAddEmb n)
    let U_ctrl : LayeredCircuit ((1 + a) + n) := (Ψ'.append Cneg').append Ψ'.adjoint
    let H0 := LayeredCircuit.single (placed1 Gate.hadamard (0 : Fin ((1 + a) + n))) (by simp)
    let U_lin := (H0.append U_ctrl).append H0
    IsIsoSPUE U_ctrl.toCLM (stateProjIso (plusZeroState a))
      ((p : ℂ) • matrixToCLM (linearOp n)) ∧
    IsIsoSPUE U_lin.toCLM (stateProjIso (zeroKet (1 + a)))
      ((p : ℂ) • matrixToCLM (linearOp n)) := by
  intro a
  let eC : Fin ((2 * n + 2) + n) ↪ Fin ((1 + a) + n) := linearCnegEmb n k
  let Cneg' : LayeredCircuit ((1 + a) + n) := Cneg.mapWires eC
  let eΨa : Fin ((n + 1) + k) ↪ Fin (1 + a) := linearPsiAncEmb n k
  let Ψa : LayeredCircuit (1 + a) := Ψ.mapWires eΨa
  let Ψ' : LayeredCircuit ((1 + a) + n) := Ψa.mapWires (Fin.castAddEmb n)
  let U_ctrl : LayeredCircuit ((1 + a) + n) := (Ψ'.append Cneg').append Ψ'.adjoint
  let H0 := LayeredCircuit.single (placed1 Gate.hadamard (0 : Fin ((1 + a) + n))) (by simp)
  let U_lin := (H0.append U_ctrl).append H0
  have hCneg'_adj : ContinuousLinearMap.adjoint Cneg'.toCLM = Cneg'.toCLM :=
    LayeredCircuit.toCLM_mapWires_adjoint_self eC Cneg hCadj
  let ψ : Qubits (n + 1) :=
    ((Real.sqrt p : ℝ) : ℂ) • withFlag (betaState n) true +
    ((Real.sqrt (1 - p) : ℝ) : ℂ) • withFlag γ false
  let φ_plus : Qubits (1 + a) := Ψa.eval (plusZeroState a)
  have hφ_plus_apply : ∀ u : Fin (1 + a) → Bool,
      φ_plus.ofLp u =
        if ∀ i : Fin (k + n), u ⟨1 + (n + 1) + i.val, by dsimp [a]; omega⟩ = false then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ψ.ofLp (fun i : Fin (n + 1) => u ⟨1 + i.val, by dsimp [a]; omega⟩)
        else 0 := by
    intro u
    let z0 : Fin (1 + a) → Bool := fun _ => false
    let z1 : Fin (1 + a) → Bool := fun q => decide (q.val = 0)
    have hplus_decomp : plusZeroState a =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket z0 + ket z1) := by
      ext w
      rw [plusZeroState_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply, ket_apply]
      by_cases hj : ∀ j : Fin a, w ⟨1 + j.val, by omega⟩ = false
      · rw [ite_eq_left hj]
        cases hw0 : w ⟨0, by omega⟩
        · have hwz0 : w = z0 := by
            ext q; by_cases hq : q.val = 0
            · have : q = ⟨0, by omega⟩ := Fin.ext hq; rw [this, hw0]
            · have hqeq : q = ⟨1 + (q.val - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hqeq]; exact hj ⟨q.val - 1, by omega⟩
          have hwz1 : w ≠ z1 := fun h => by
            have := congrFun h ⟨0, by omega⟩; rw [hw0] at this; simp [z1] at this
          rw [ite_eq_left hwz0, ite_eq_right hwz1]; ring
        · have hwz1 : w = z1 := by
            ext q; by_cases hq : q.val = 0
            · have : q = ⟨0, by omega⟩ := Fin.ext hq; rw [this, hw0]; simp [z1]
            · have hqeq : q = ⟨1 + (q.val - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hqeq, hj ⟨q.val - 1, by omega⟩]; simp [z1]
          have hwz0 : w ≠ z0 := fun h => by
            have := congrFun h ⟨0, by omega⟩; rw [hw0] at this; simp [z0] at this
          rw [ite_eq_right hwz0, ite_eq_left hwz1]; ring
      · rw [ite_eq_right hj]
        have hwz0 : w ≠ z0 := fun h => hj fun j => by rw [h]
        have hwz1 : w ≠ z1 := fun h => hj fun j => by rw [h]; simp [z1]
        rw [ite_eq_right hwz0, ite_eq_right hwz1]; ring
    have hΨa_ket : ∀ b : Bool,
        (Ψa.eval (ket (fun q : Fin (1 + a) => if q.val = 0 then b else false))).ofLp u =
          if u ⟨0, by omega⟩ = b ∧
              ∀ i : Fin (k + n), u ⟨1 + (n + 1) + i.val, by dsimp [a]; omega⟩ = false then
            ψ.ofLp (fun i : Fin (n + 1) => u ⟨1 + i.val, by dsimp [a]; omega⟩)
          else 0 := by
      intro b
      rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires]
      have hmat : ∀ w : Fin ((n + 1) + k) → Bool,
          (Ψ.matrix : Matrix _ (Fin ((n + 1) + k) → Bool) ℂ) w (fun _ => false) =
            (withZeroAnc ψ k).ofLp w := by
        intro w
        have := congrArg (fun v : Qubits _ => v.ofLp w) hΨ
        simpa [LayeredCircuit.eval_ket_apply, zeroKet_eq_ket, ψ] using this
      have heΨa : ∀ q : Fin ((n + 1) + k),
          eΨa q = ⟨1 + q.val, by dsimp [a]; omega⟩ := fun _ => rfl
      have hcomp_0 : (fun q : Fin (1 + a) => if q.val = 0 then b else false) ∘ eΨa =
          fun _ => false := by
        ext i; dsimp only [Function.comp_apply]; rw [heΨa]
        exact ite_eq_right (by simp)
      rw [hcomp_0, hmat]
      have hagree : AgreeOff eΨa u (fun q => if q.val = 0 then b else false) ↔
          u ⟨0, by omega⟩ = b ∧
            ∀ j : Fin n, u ⟨1 + (n + 1 + k) + j.val, by dsimp [a]; omega⟩ = false := by
        constructor
        · intro ha
          refine ⟨?_, fun j => ?_⟩
          · have := ha ⟨0, by omega⟩ (fun i hi => by
              rw [heΨa] at hi; have := congrArg Fin.val hi; simp at this)
            simpa using this
          · have := ha ⟨1 + (n + 1 + k) + j.val, by dsimp [a]; omega⟩ (fun i hi => by
              rw [heΨa] at hi; have := congrArg Fin.val hi; simp at this; omega)
            simpa [show 1 + (n + 1 + k) + j.val ≠ 0 by omega] using this
        · rintro ⟨h0, hfan⟩ q hq
          by_cases hq0 : q.val = 0
          · have : q = ⟨0, by omega⟩ := Fin.ext hq0; simpa [this] using h0
          · have hqge : 1 + (n + 1 + k) ≤ q.val := by
              by_contra hlt; push Not at hlt
              exact hq ⟨q.val - 1, by omega⟩ (by rw [heΨa]; apply Fin.ext; simp; omega)
            have hqeq : q = ⟨1 + (n + 1 + k) + (q.val - (1 + (n + 1 + k))),
                by dsimp [a]; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hqeq]; dsimp only
            rw [ite_eq_right (show 1 + (n + 1 + k) + (q.val - (1 + (n + 1 + k))) ≠ 0 by omega)]
            exact hfan ⟨q.val - (1 + (n + 1 + k)), by dsimp [a] at q; omega⟩
      rw [withZeroAnc_apply]
      have hcond_iff : (u ⟨0, by omega⟩ = b ∧
          ∀ j : Fin n, u ⟨1 + (n + 1 + k) + j.val, by dsimp [a]; omega⟩ = false) ∧
          (∀ j : Fin k, (u ∘ eΨa) ⟨n + 1 + j.val, by omega⟩ = false) ↔
          u ⟨0, by omega⟩ = b ∧
            ∀ i : Fin (k + n), u ⟨1 + (n + 1) + i.val, by dsimp [a]; omega⟩ = false := by
        constructor
        · rintro ⟨⟨h0, hfan⟩, hprep⟩
          refine ⟨h0, fun i => ?_⟩
          by_cases hik : i.val < k
          · have := hprep ⟨i.val, hik⟩
            dsimp only [Function.comp_apply] at this; rw [heΨa] at this
            convert this using 2; apply Fin.ext; simp; omega
          · have := hfan ⟨i.val - k, by omega⟩
            have heq : (⟨1 + (n + 1) + i.val, by dsimp [a]; omega⟩ : Fin (1 + a)) =
                ⟨1 + (n + 1 + k) + (i.val - k), by dsimp [a]; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq]; exact this
        · rintro ⟨h0, hall⟩
          refine ⟨⟨h0, fun j => ?_⟩, fun j => ?_⟩
          · have := hall ⟨k + j.val, by omega⟩
            have heq : (⟨1 + (n + 1 + k) + j.val, by dsimp [a]; omega⟩ : Fin (1 + a)) =
                ⟨1 + (n + 1) + (k + j.val), by dsimp [a]; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq]; exact this
          · have := hall ⟨j.val, by omega⟩
            dsimp only [Function.comp_apply]; rw [heΨa]
            convert this using 2; apply Fin.ext; simp; omega
      by_cases hA : AgreeOff eΨa u (fun q => if q.val = 0 then b else false)
      · rw [ite_eq_left hA]
        by_cases hP : ∀ j : Fin k, (u ∘ eΨa) ⟨n + 1 + j.val, by omega⟩ = false
        · rw [ite_eq_left hP, ite_eq_left (hcond_iff.mp ⟨hagree.mp hA, hP⟩)]; rfl
        · rw [ite_eq_right hP,
            ite_eq_right (fun hc => hP (hcond_iff.mpr hc).2)]
      · rw [ite_eq_right hA,
          ite_eq_right (fun hc => hA (hagree.mpr (hcond_iff.mpr hc).1))]
    simp only [φ_plus]
    rw [hplus_decomp, map_smul, map_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have hz0_eq : z0 = fun q : Fin (1 + a) => if q.val = 0 then false else false := by
      ext q; simp [z0]
    have hz1_eq : z1 = fun q : Fin (1 + a) => if q.val = 0 then true else false := by
      ext q; simp [z1]
    rw [hz0_eq, hz1_eq, hΨa_ket false, hΨa_ket true]
    by_cases hzeros : ∀ i : Fin (k + n), u ⟨1 + (n + 1) + i.val, by dsimp [a]; omega⟩ = false
    · rw [ite_eq_left hzeros]
      cases hu0 : u ⟨0, by omega⟩ <;> simp [hzeros]
    · rw [ite_eq_right hzeros]
      have h1 : ¬(u ⟨0, by omega⟩ = false ∧
          ∀ i : Fin (k + n), u ⟨1 + (n + 1) + i.val, by dsimp [a]; omega⟩ = false) :=
        fun h => hzeros h.2
      have h2 : ¬(u ⟨0, by omega⟩ = true ∧
          ∀ i : Fin (k + n), u ⟨1 + (n + 1) + i.val, by dsimp [a]; omega⟩ = false) :=
        fun h => hzeros h.2
      rw [ite_eq_right h1, ite_eq_right h2]; ring
  have hnorm_φ_plus : ‖φ_plus‖ = 1 := by
    simp only [φ_plus, LinearIsometryEquiv.norm_map, norm_plusZeroState]
  have hSPUE_Cneg' : IsIsoSPUE Cneg'.toCLM (stateProjIso φ_plus)
      ((p : ℂ) • matrixToCLM (linearOp n)) := by
    have hbase := (isIsoSPUE_selectOp_flagged hn hp0 hp1 hγ).1.1.2.2.2
    refine ⟨⟨⟨Cneg'.toCLM_mem_unitary, isPartialIsometry_stateProjIso hnorm_φ_plus,
      isPartialIsometry_stateProjIso hnorm_φ_plus, ?_⟩, hCneg'_adj⟩,
      adjoint_stateProjIso_comp_self hnorm_φ_plus⟩
    apply clm_ext_inner_ket
    intro y x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    have hbase_yx := congrArg
      (fun T : Qubits n →L[ℂ] Qubits n => inner ℂ (ket y) (T (ket x))) hbase
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      sub_apply, smul_apply, inner_sub_right, inner_smul_right] at hbase_yx
    change inner ℂ (stateProjIso φ_plus (ket y)) (Cneg'.toCLM (stateProjIso φ_plus (ket x))) =
      inner ℂ (ket y) (((p : ℂ) • matrixToCLM (linearOp n)) (ket x))
    let padB : Bool → (Fin (n + 1) → Bool) → (Fin (1 + a) → Bool) := fun b v q =>
      if h0 : q.val = 0 then b
      else if h1 : q.val < 1 + (n + 1) then v ⟨q.val - 1, by omega⟩
      else false
    have heC : ∀ q : Fin ((2 * n + 2) + n), eC q =
        if h1 : q.val < n + 2 then ⟨q.val, by dsimp [a]; omega⟩
        else if h2 : q.val < 2 * n + 2 then
          ⟨1 + (n + 1 + k) + (q.val - (n + 2)), by dsimp [a]; omega⟩
        else ⟨(1 + a) + (q.val - (2 * n + 2)), by dsimp [a]; omega⟩ := fun _ => rfl
    have hCneg'_ket : ∀ (b : Bool) (v : Fin (n + 1) → Bool),
        Cneg'.toCLM (ket (Fin.append (padB b v) x)) =
          (if b then -selectPhase n (Fin.append v x) else 1) •
            ket (Fin.append (padB b v) x) := by
      intro b v
      let s := Fin.append (padB b v) x
      have hse_anc : ∀ j : Fin n, (s ∘ eC) ⟨n + 2 + j.val, by omega⟩ = false := by
        intro j
        have he : eC ⟨n + 2 + j.val, by omega⟩ =
            Fin.castAdd n ⟨1 + (n + 1 + k) + j.val, by dsimp [a]; omega⟩ := by
          apply Fin.ext; rw [heC, dite_eq_right (by simp), dite_eq_left (by simp; omega)]
          simp
        simp only [Function.comp_apply, he, s, Fin.append_left]
        dsimp only [padB]
        rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
      have hCs := hCrun (s ∘ eC) hse_anc
      have hb_eq : (s ∘ eC) ⟨0, by omega⟩ = b := by
        have he : eC ⟨0, by omega⟩ = Fin.castAdd n ⟨0, by omega⟩ := by
          apply Fin.ext; rw [heC, dite_eq_left (by simp)]; rfl
        simp only [Function.comp_apply, he, s, Fin.append_left]
        dsimp only [padB]; rw [dite_eq_left rfl]
      have hph_eq : selectPhase n (fun q =>
          if h : q.val < n + 1 then (s ∘ eC) ⟨1 + q.val, by omega⟩
          else (s ∘ eC) ⟨2 * n + 2 + (q.val - (n + 1)), by omega⟩) =
          selectPhase n (Fin.append v x) := by
        congr 1; ext q
        by_cases hq : q.val < n + 1
        · rw [dite_eq_left hq]
          have he : eC ⟨1 + q.val, by omega⟩ = Fin.castAdd n ⟨1 + q.val, by dsimp [a]; omega⟩ := by
            apply Fin.ext; rw [heC, dite_eq_left (by simp; omega)]; rfl
          have hq' : q = Fin.castAdd n ⟨q.val, hq⟩ := Fin.ext rfl
          simp only [Function.comp_apply, he, s, Fin.append_left]
          dsimp only [padB]
          rw [dite_eq_right (by simp), dite_eq_left (by simp; omega)]
          conv_rhs => rw [hq', Fin.append_left]
          congr 1; apply Fin.ext; simp
        · rw [dite_eq_right hq]
          have he : eC ⟨2 * n + 2 + (q.val - (n + 1)), by omega⟩ =
              Fin.natAdd (1 + a) ⟨q.val - (n + 1), by omega⟩ := by
            apply Fin.ext; rw [heC, dite_eq_right (by simp; omega), dite_eq_right (by simp)]
            simp
          have hq' : q = Fin.natAdd (n + 1) ⟨q.val - (n + 1), by omega⟩ :=
            Fin.ext (by simp; omega)
          simp only [Function.comp_apply, he, s, Fin.append_right]
          conv_rhs => rw [hq', Fin.append_right]
      ext w
      rw [LayeredCircuit.toCLM_apply, LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires,
        PiLp.smul_apply, smul_eq_mul, ket_apply]
      have hmat : ∀ z : Fin ((2 * n + 2) + n) → Bool,
          (Cneg.matrix : Matrix _ _ ℂ) z (s ∘ eC) =
            if z = s ∘ eC then (if b then -selectPhase n (Fin.append v x) else 1) else 0 := by
        intro z
        have := congrArg (fun u : Qubits _ => u.ofLp z) hCs
        rw [LayeredCircuit.eval_ket_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, hb_eq,
          hph_eq] at this
        simpa [mul_ite] using this
      by_cases hws : w = s
      · subst hws
        rw [ite_eq_left (by intro q _; rfl : AgreeOff eC s s), hmat (s ∘ eC),
          ite_eq_left rfl, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right hws, mul_zero]
        by_cases ha : AgreeOff eC w s
        · rw [ite_eq_left ha, hmat (w ∘ eC)]
          have hne : w ∘ eC ≠ s ∘ eC := fun hcomp => hws <| by
            ext q
            by_cases hq : ∃ i, eC i = q
            · rcases hq with ⟨i, rfl⟩; exact congrFun hcomp i
            · exact ha q (fun i hi => hq ⟨i, hi⟩)
          rw [ite_eq_right hne]
        · rw [ite_eq_right ha]
    have hφ_exp : ∀ z : Fin n → Bool,
        stateProjIso φ_plus (ket z) =
          ∑ b : Bool, ∑ v : Fin (n + 1) → Bool,
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp v) • ket (Fin.append (padB b v) z) := by
      intro z; ext w
      rw [stateProjIso_apply, hφ_plus_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply]
      simp_rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
      let u0 : Fin (1 + a) → Bool := fun i => w (Fin.castAdd n i)
      let b0 : Bool := u0 ⟨0, by omega⟩
      let v0 : Fin (n + 1) → Bool := fun i => u0 ⟨1 + i.val, by dsimp [a]; omega⟩
      change (if ∀ i : Fin (k + n), u0 ⟨1 + (n + 1) + i.val, by dsimp [a]; omega⟩ = false then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp v0 else 0) *
          (if (fun j : Fin n => w (Fin.natAdd (1 + a) j)) = z then 1 else 0) = _
      by_cases hcond :
          (∀ i : Fin (k + n), u0 ⟨1 + (n + 1) + i.val, by dsimp [a]; omega⟩ = false) ∧
          (fun j : Fin n => w (Fin.natAdd (1 + a) j)) = z
      · rcases hcond with ⟨hzeros, hz⟩
        rw [ite_eq_left hzeros, ite_eq_left hz, mul_one, Finset.sum_eq_single b0]
        · rw [Finset.sum_eq_single v0]
          · have hw : w = Fin.append (padB b0 v0) z := by
              apply (splitBitsEquiv (1 + a) n).injective
              apply Prod.ext
              · ext q
                simp only [splitBitsEquiv_apply, Fin.append_left]
                dsimp only [padB]
                by_cases hq0 : q.val = 0
                · rw [dite_eq_left hq0]; have : q = ⟨0, by omega⟩ := Fin.ext hq0; rw [this]
                · rw [dite_eq_right hq0]
                  by_cases hq1 : q.val < 1 + (n + 1)
                  · rw [dite_eq_left hq1]
                    have hqeq : q = ⟨1 + (q.val - 1), by dsimp [a]; omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    simpa [v0, u0] using congrArg w (congrArg (Fin.castAdd n) hqeq)
                  · rw [dite_eq_right hq1]
                    have := hzeros ⟨q.val - (1 + (n + 1)), by dsimp [a] at q; omega⟩
                    have hqeq : (⟨1 + (n + 1) + (q.val - (1 + (n + 1))), by dsimp [a]; omega⟩ :
                        Fin (1 + a)) = q := Fin.ext (by dsimp only; omega)
                    simpa [hqeq, u0] using this
              · ext j; simp only [splitBitsEquiv_apply, Fin.append_right]
                exact congrFun hz j
            rw [ite_eq_left hw, mul_one]
          · intro v _ hvne
            have hne : w ≠ Fin.append (padB b0 v) z := fun h => hvne <| by
              ext i
              have := congrFun h (Fin.castAdd n ⟨1 + i.val, by dsimp [a]; omega⟩)
              simp only [Fin.append_left, padB, show ¬(1 + i.val = 0) by omega, dite_false,
                show 1 + i.val < 1 + (n + 1) by omega, dite_true] at this
              have hi : (⟨1 + i.val - 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp)
              rw [hi] at this; exact this.symm
            rw [ite_eq_right hne, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ v0)).elim
        · intro b _ hbne
          apply Finset.sum_eq_zero; intro v _
          have hne : w ≠ Fin.append (padB b v) z := fun h => hbne <| by
            have := congrFun h (Fin.castAdd n ⟨0, by omega⟩)
            simpa [b0, u0, Fin.append_left, padB] using this.symm
          rw [ite_eq_right hne, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ b0)).elim
      · have hL0 :
            (if ∀ i : Fin (k + n), u0 ⟨1 + (n + 1) + i.val, by dsimp [a]; omega⟩ = false then
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp v0 else 0) *
            (if (fun j : Fin n => w (Fin.natAdd (1 + a) j)) = z then 1 else 0) = 0 := by
          by_cases h1 : ∀ i : Fin (k + n), u0 ⟨1 + (n + 1) + i.val, by dsimp [a]; omega⟩ = false
          · have h2 : (fun j : Fin n => w (Fin.natAdd (1 + a) j)) ≠ z := fun h2 => hcond ⟨h1, h2⟩
            rw [ite_eq_right h2, mul_zero]
          · rw [ite_eq_right h1, zero_mul]
        rw [hL0]
        symm; apply Finset.sum_eq_zero; intro b _
        apply Finset.sum_eq_zero; intro v _
        have hne : w ≠ Fin.append (padB b v) z := fun hw => hcond <| by
          refine ⟨fun i => ?_, funext fun j => ?_⟩
          · simp only [u0, hw, Fin.append_left]
            dsimp only [padB]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          · simp only [hw, Fin.append_right]
        rw [ite_eq_right hne, mul_zero]
    have hψ_exp : ∀ z : Fin n → Bool,
        stateProjIso ψ (ket z) = ∑ v : Fin (n + 1) → Bool, ψ.ofLp v • ket (Fin.append v z) := by
      intro z; ext w
      rw [stateProjIso_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
      let v0 : Fin (n + 1) → Bool := fun i => w (Fin.castAdd n i)
      by_cases hz : (fun j : Fin n => w (Fin.natAdd (n + 1) j)) = z
      · rw [ite_eq_left hz, mul_one, Finset.sum_eq_single v0]
        · have hw : w = Fin.append v0 z := by
            apply (splitBitsEquiv (n + 1) n).injective
            exact Prod.ext
              (funext fun i => by simp only [splitBitsEquiv_apply, v0, Fin.append_left])
              (funext fun j => by
                simp only [splitBitsEquiv_apply, Fin.append_right]
                exact congrFun hz j)
          rw [ite_eq_left hw, mul_one]
        · intro v _ hvne
          have hne : w ≠ Fin.append v z := fun h => hvne <| by
            ext i; have := congrFun h (Fin.castAdd n i); simpa [v0, Fin.append_left] using this.symm
          rw [ite_eq_right hne, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ v0)).elim
      · rw [ite_eq_right hz, mul_zero]
        symm; apply Finset.sum_eq_zero; intro v _
        have hne : w ≠ Fin.append v z := fun h => hz <| by
          ext j; have := congrFun h (Fin.natAdd (n + 1) j); simpa [Fin.append_right] using this
        rw [ite_eq_right hne, mul_zero]
    have hinner_ket : ∀ {m : ℕ} (a₁ a₂ : Fin m → Bool),
        inner ℂ (ket a₁) (ket a₂) = if a₁ = a₂ then 1 else 0 := by
      intro m a₁ a₂
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      by_cases h : a₁ = a₂
      · subst h; rw [ite_eq_left rfl, Finset.sum_eq_single a₁]
        · simp [ket_apply]
        · intro z _ hz; simp [ket_apply, hz]
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero; intro z _
        by_cases hz : z = a₁
        · subst hz; simp [ket_apply, h]
        · simp [ket_apply, hz]
    have hLHS_eval :
        inner ℂ (stateProjIso φ_plus (ket y)) (Cneg'.toCLM (stateProjIso φ_plus (ket x))) =
        (2 : ℂ)⁻¹ * (inner ℂ (ket y) (ket x) -
          inner ℂ (stateProjIso ψ (ket y)) (selectOp n (stateProjIso ψ (ket x)))) := by
      have hhalf :
          star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by norm_num)]
        simp
      have hpad_iff : ∀ (b₁ b₂ : Bool) (v₁ v₂ : Fin (n + 1) → Bool),
          Fin.append (padB b₁ v₁) y = Fin.append (padB b₂ v₂) x ↔
            b₁ = b₂ ∧ Fin.append v₁ y = Fin.append v₂ x := by
        intro b₁ b₂ v₁ v₂
        constructor
        · intro h
          have hb : b₁ = b₂ := by
            have := congrFun h (Fin.castAdd n ⟨0, by omega⟩)
            simpa [Fin.append_left, padB] using this
          have hv : v₁ = v₂ := funext fun i => by
            have := congrFun h (Fin.castAdd n ⟨1 + i.val, by dsimp [a]; omega⟩)
            simp only [Fin.append_left, padB, show ¬(1 + i.val = 0) by omega, dite_false,
              show 1 + i.val < 1 + (n + 1) by omega, dite_true] at this
            have hi : (⟨1 + i.val - 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp)
            simpa [hi] using this
          have hyx : y = x := funext fun j => by
            have := congrFun h (Fin.natAdd (1 + a) j); simpa [Fin.append_right] using this
          exact ⟨hb, by rw [hv, hyx]⟩
        · rintro ⟨rfl, h⟩
          have hv : v₁ = v₂ := funext fun i => by
            have := congrFun h (Fin.castAdd n i); simpa [Fin.append_left] using this
          have hyx : y = x := funext fun j => by
            have := congrFun h (Fin.natAdd (n + 1) j); simpa [Fin.append_right] using this
          rw [hv, hyx]
      rw [hφ_exp y, hφ_exp x]
      simp_rw [map_sum, map_smul, hCneg'_ket, smul_smul, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hinner_ket, hpad_iff, starRingEnd_apply]
      have hterm_b : ∀ b₁ : Bool,
          (∑ v₁ : Fin (n + 1) → Bool, ∑ b₂ : Bool, ∑ v₂ : Fin (n + 1) → Bool,
            star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp v₁) *
              (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp v₂) *
                (if b₂ then -selectPhase n (Fin.append v₂ x) else 1) *
                (if b₁ = b₂ ∧ Fin.append v₁ y = Fin.append v₂ x then (1 : ℂ) else 0))) =
          (2 : ℂ)⁻¹ * ∑ v₁ : Fin (n + 1) → Bool, ∑ v₂ : Fin (n + 1) → Bool,
            star (ψ.ofLp v₁) * ψ.ofLp v₂ *
              (if b₁ then -selectPhase n (Fin.append v₂ x) else 1) *
              (if Fin.append v₁ y = Fin.append v₂ x then (1 : ℂ) else 0) := by
        intro b₁
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          simp only [true_and, star_mul']
          linear_combination
            (star (ψ.ofLp v₁) * ψ.ofLp v₂ *
              (if b₁ then -selectPhase n (Fin.append v₂ x) else 1) *
              (if Fin.append v₁ y = Fin.append v₂ x then (1 : ℂ) else 0)) * hhalf
        · intro b₂ _ hbne
          apply Finset.sum_eq_zero; intro v₂ _
          simp [Ne.symm hbne]
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      simp_rw [hterm_b]
      rw [Fintype.sum_bool]
      have hψ_norm1 : ‖ψ‖ = 1 := by
        have horth : inner ℂ (withFlag (betaState n) true) (withFlag γ false) = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          apply Finset.sum_eq_zero; intro w _
          cases hf : w (Fin.last n) <;> simp [withFlag_apply, hf]
        have hsq : ‖ψ‖ ^ 2 = 1 := by
          have h1 := norm_add_sq (𝕜 := ℂ)
            (((Real.sqrt p : ℝ) : ℂ) • withFlag (betaState n) true)
            (((Real.sqrt (1 - p) : ℝ) : ℂ) • withFlag γ false)
          have hi : inner ℂ (((Real.sqrt p : ℝ) : ℂ) • withFlag (betaState n) true)
              (((Real.sqrt (1 - p) : ℝ) : ℂ) • withFlag γ false) = 0 := by
            rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
          rw [hi, RCLike.zero_re, mul_zero, add_zero] at h1
          have hsq' : ‖ψ‖ ^ 2 =
              ‖((Real.sqrt p : ℝ) : ℂ) • withFlag (betaState n) true‖ ^ 2 +
              ‖((Real.sqrt (1 - p) : ℝ) : ℂ) • withFlag γ false‖ ^ 2 := by simpa [ψ, sq] using h1
          rw [hsq', norm_smul, norm_smul, norm_withFlag, norm_withFlag, norm_betaState hn, hγ,
            mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt hp0, Real.sq_sqrt (by linarith)]
          ring
        nlinarith [norm_nonneg ψ]
      have hS_sum : inner ℂ (stateProjIso ψ (ket y)) (selectOp n (stateProjIso ψ (ket x))) =
          ∑ v₁ : Fin (n + 1) → Bool, ∑ v₂ : Fin (n + 1) → Bool,
            star (ψ.ofLp v₁) * ψ.ofLp v₂ * selectPhase n (Fin.append v₂ x) *
              (if Fin.append v₁ y = Fin.append v₂ x then (1 : ℂ) else 0) := by
        rw [hψ_exp y, hψ_exp x]
        simp_rw [map_sum, map_smul, selectOp_ket, smul_smul, sum_inner, inner_sum,
          inner_smul_left, inner_smul_right, hinner_ket, starRingEnd_apply]
        refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => by ring
      have hI_sum : inner ℂ (ket y) (ket x) =
          ∑ v₁ : Fin (n + 1) → Bool, ∑ v₂ : Fin (n + 1) → Bool,
            star (ψ.ofLp v₁) * ψ.ofLp v₂ * 1 *
              (if Fin.append v₁ y = Fin.append v₂ x then (1 : ℂ) else 0) := by
        have h1 : inner ℂ (stateProjIso ψ (ket y)) (stateProjIso ψ (ket x)) =
            inner ℂ (ket y) (ket x) := by
          rw [inner_stateProjIso, inner_self_eq_norm_sq_to_K, hψ_norm1]; simp
        rw [← h1, hψ_exp y, hψ_exp x]
        simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hinner_ket,
          starRingEnd_apply]
        refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => by ring
      simp only [↓reduceIte, Bool.false_eq_true, mul_neg, neg_mul, Finset.sum_neg_distrib]
      rw [← hS_sum, ← hI_sum, hinner_ket y x]
      ring
    have hbase_yx' :
        inner ℂ (stateProjIso ψ (ket y)) (selectOp n (stateProjIso ψ (ket x))) =
          inner ℂ (ket y) (ket x) -
            ((2 * p : ℝ) : ℂ) * inner ℂ (ket y) (matrixToCLM (linearOp n) (ket x)) := hbase_yx
    rw [hLHS_eval, hbase_yx', smul_apply, inner_smul_right]
    push_cast
    ring
  have hSPUE_ctrl : IsIsoSPUE U_ctrl.toCLM (stateProjIso (plusZeroState a))
      ((p : ℂ) • matrixToCLM (linearOp n)) := by
    have hU_eq : U_ctrl.toCLM =
        ContinuousLinearMap.adjoint Ψ'.toCLM ∘L Cneg'.toCLM ∘L Ψ'.toCLM := by
      simp [U_ctrl, LayeredCircuit.toCLM_append, LayeredCircuit.toCLM_adjoint]
    have hV_comp : Ψ'.toCLM ∘L stateProjIso (plusZeroState a) = stateProjIso φ_plus := by
      ext v; rw [ContinuousLinearMap.comp_apply, mapWires_castAdd_stateProjIso]
    have hV_comp_adj : ContinuousLinearMap.adjoint (stateProjIso (plusZeroState a)) ∘L
        ContinuousLinearMap.adjoint Ψ'.toCLM =
          ContinuousLinearMap.adjoint (stateProjIso φ_plus) := by
      rw [← ContinuousLinearMap.adjoint_comp, hV_comp]
    have hU_adj : ContinuousLinearMap.adjoint U_ctrl.toCLM = U_ctrl.toCLM := by
      rw [hU_eq, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, hCneg'_adj]; rfl
    refine ⟨⟨⟨U_ctrl.toCLM_mem_unitary, isPartialIsometry_stateProjIso (norm_plusZeroState a),
      isPartialIsometry_stateProjIso (norm_plusZeroState a), ?_⟩, hU_adj⟩,
      adjoint_stateProjIso_comp_self (norm_plusZeroState a)⟩
    rw [hU_eq]
    calc
      ContinuousLinearMap.adjoint (stateProjIso (plusZeroState a)) ∘L
          (ContinuousLinearMap.adjoint Ψ'.toCLM ∘L Cneg'.toCLM ∘L Ψ'.toCLM) ∘L
          stateProjIso (plusZeroState a)
        = (ContinuousLinearMap.adjoint (stateProjIso (plusZeroState a)) ∘L
            ContinuousLinearMap.adjoint Ψ'.toCLM) ∘L Cneg'.toCLM ∘L
            (Ψ'.toCLM ∘L stateProjIso (plusZeroState a)) := rfl
      _ = ContinuousLinearMap.adjoint (stateProjIso φ_plus) ∘L Cneg'.toCLM ∘L
            stateProjIso φ_plus := by rw [hV_comp, hV_comp_adj]
      _ = (p : ℂ) • matrixToCLM (linearOp n) := hSPUE_Cneg'.1.1.2.2.2
  have hSPUE_lin : IsIsoSPUE U_lin.toCLM (stateProjIso (zeroKet (1 + a)))
      ((p : ℂ) • matrixToCLM (linearOp n)) := by
    let Ha : LayeredCircuit (1 + a) :=
      LayeredCircuit.single (placed1 Gate.hadamard (0 : Fin (1 + a))) (by simp)
    have hHa_map : (Ha.mapWires (Fin.castAddEmb n)).toCLM = H0.toCLM := by
      have hcl : LayeredCircuit.single
          (placed1 Gate.hadamard (Fin.castAdd n (0 : Fin (1 + a)))) (by simp) = H0 := by
        congr 1
      rw [← hcl]
      exact toCLM_mapWires_castAdd_single_placed1 (m := n) Gate.hadamard (0 : Fin (1 + a))
    have hH0_adj : ContinuousLinearMap.adjoint H0.toCLM = H0.toCLM := by
      rw [H0.toCLM_eq_matrixToCLM, matrixToCLM_adjoint]
      congr 1; ext y x
      rw [Matrix.conjTranspose_apply, LayeredCircuit.matrix_single,
        placed1_matrix_apply, placed1_matrix_apply]
      have hiff : (∀ j : Fin ((1 + a) + n), j ≠ 0 → x j = y j) ↔
          ∀ j : Fin ((1 + a) + n), j ≠ 0 → y j = x j :=
        ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
      by_cases hc : ∀ j : Fin ((1 + a) + n), j ≠ 0 → y j = x j
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
        cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp [Gate.hadamard_apply]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, star_zero]
    have hUlin_eq : U_lin.toCLM =
        ContinuousLinearMap.adjoint (Ha.mapWires (Fin.castAddEmb n)).toCLM ∘L
          U_ctrl.toCLM ∘L (Ha.mapWires (Fin.castAddEmb n)).toCLM := by
      rw [hHa_map, hH0_adj]
      simp [U_lin, LayeredCircuit.toCLM_append]
    rw [hUlin_eq]
    exact isIsoSPUE_conj_prep hSPUE_ctrl Ha rfl
  exact ⟨hSPUE_ctrl, hSPUE_lin⟩

/-- Generic linear SPUE constructor: given any `Ψ : LayeredCircuit ((n + 1) + k)` preparing
`withZeroAnc (√p |β_n⟩|1⟩ + √(1 - p) |γ⟩|0⟩) k`, builds:
1. `U_ctrl` on `(1 + a) + n` qubits (`a = (n + 1 + k) + n`) realizing an isometric SPUE of
   `p • L_n` projected on `|+⟩|0^a⟩` (`plusZeroState a`), and
2. `U_linear = (H ⊗ 1) U_ctrl (H ⊗ 1)` realizing an isometric SPUE of `p • L_n` projected on
   `|0^{1 + a}⟩` (i.e., an exact block-encoding of `L_n` with normalization `1 / p`). -/
theorem exists_spue_linear_from_prep {n k : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {γ : Qubits n} (hγ : ‖γ‖ = 1) (Ψ : LayeredCircuit ((n + 1) + k))
    (hΨ : Ψ.eval (zeroKet ((n + 1) + k)) =
      withZeroAnc (((Real.sqrt p : ℝ) : ℂ) • withFlag (betaState n) true +
        ((Real.sqrt (1 - p) : ℝ) : ℂ) • withFlag γ false) k) :
    let a := ((n + 1) + k) + n
    ∃ U_ctrl : LayeredCircuit ((1 + a) + n),
      let H0 := LayeredCircuit.single (placed1 Gate.hadamard (0 : Fin ((1 + a) + n))) (by simp)
      let U_lin := (H0.append U_ctrl).append H0
      U_ctrl.depth ≤ 2 * Ψ.depth + 2 * Nat.clog 2 n + 4 ∧
      U_ctrl.size = 2 * Ψ.size + 3 * n + 1 ∧
      U_lin.depth ≤ 2 * Ψ.depth + 2 * Nat.clog 2 n + 6 ∧
      U_lin.size = 2 * Ψ.size + 3 * n + 3 ∧
      IsIsoSPUE U_ctrl.toCLM (stateProjIso (plusZeroState a))
        ((p : ℂ) • matrixToCLM (linearOp n)) ∧
      IsIsoSPUE U_lin.toCLM (stateProjIso (zeroKet (1 + a)))
        ((p : ℂ) • matrixToCLM (linearOp n)) := by
  intro a
  rcases prop_ctrlNegSelectOp hn with ⟨Cneg, hCd, hCs, hCadj, hCrun⟩
  have ⟨hS1, hS2⟩ := isIsoSPUE_linear_of_prep_cneg hn hp0 hp1 hγ Ψ hΨ Cneg hCadj hCrun
  let Cneg' : LayeredCircuit ((1 + a) + n) := Cneg.mapWires (linearCnegEmb n k)
  let Ψ' : LayeredCircuit ((1 + a) + n) :=
    (Ψ.mapWires (linearPsiAncEmb n k)).mapWires (Fin.castAddEmb n)
  let U_ctrl : LayeredCircuit ((1 + a) + n) := (Ψ'.append Cneg').append Ψ'.adjoint
  refine ⟨U_ctrl, ?_, ?_, ?_, ?_, hS1, hS2⟩
  · simp only [U_ctrl, Ψ', Cneg', LayeredCircuit.depth_append, LayeredCircuit.depth_adjoint,
      LayeredCircuit.depth_mapWires]; omega
  · simp only [U_ctrl, Ψ', Cneg', LayeredCircuit.size_append, LayeredCircuit.size_adjoint,
      LayeredCircuit.size_mapWires]; omega
  · simp only [U_ctrl, Ψ', Cneg', LayeredCircuit.depth_append,
      LayeredCircuit.depth_single, LayeredCircuit.depth_adjoint, LayeredCircuit.depth_mapWires]
    omega
  · simp only [U_ctrl, Ψ', Cneg', LayeredCircuit.size_append,
      LayeredCircuit.size_single, LayeredCircuit.size_adjoint, LayeredCircuit.size_mapWires]
    omega

/-- Transport an existential linear SPUE pair across an arithmetic equality of ancilla counts. -/
theorem exists_spue_linear_castAnc {a₁ a₂ n dc sc dl sl : ℕ} (ha : a₁ = a₂)
    {A : Qubits n →L[ℂ] Qubits n}
    (h : ∃ U_ctrl : LayeredCircuit ((1 + a₁) + n),
      let H0 := LayeredCircuit.single (placed1 Gate.hadamard (0 : Fin ((1 + a₁) + n))) (by simp)
      let U_lin := (H0.append U_ctrl).append H0
      U_ctrl.depth ≤ dc ∧ U_ctrl.size ≤ sc ∧ U_lin.depth ≤ dl ∧ U_lin.size ≤ sl ∧
      IsIsoSPUE U_ctrl.toCLM (stateProjIso (plusZeroState a₁)) A ∧
      IsIsoSPUE U_lin.toCLM (stateProjIso (zeroKet (1 + a₁))) A) :
    ∃ U_ctrl : LayeredCircuit ((1 + a₂) + n),
      let H0 := LayeredCircuit.single (placed1 Gate.hadamard (0 : Fin ((1 + a₂) + n))) (by simp)
      let U_lin := (H0.append U_ctrl).append H0
      U_ctrl.depth ≤ dc ∧ U_ctrl.size ≤ sc ∧ U_lin.depth ≤ dl ∧ U_lin.size ≤ sl ∧
      IsIsoSPUE U_ctrl.toCLM (stateProjIso (plusZeroState a₂)) A ∧
      IsIsoSPUE U_lin.toCLM (stateProjIso (zeroKet (1 + a₂))) A := by
  subst ha; exact h

/-- **Theorem `the:formal_xketxbrax` (`main.tex` lines 915–926)**:
For every `n ≥ 1`, there exist Hermitian unitary circuits `U_ctrl` and
`U_lin = (H ⊗ 1) U_ctrl (H ⊗ 1)` on `(1 + (2n + 3)) + n` qubits (`2n + 4` ancillae) of depth
`≤ 342 * Nat.clog 2 n + 298` (`O(log n)`) and size `≤ 225 * n + 203` (`O(n)`) such that:
1. `(U_ctrl, |+⟩|0⟩)` is an isometric SPUE of `p_n L_n`;
2. `(U_lin, |0⟩)` is an isometric SPUE of `p_n L_n` (equivalently a block-encoding of `L_n`
   with normalization `1 / p_n ∈ [3 / 2, 3]`). -/
theorem thm_formal_linear_spue {n : ℕ} (hn : 1 ≤ n) :
    ∃ U_ctrl : LayeredCircuit ((1 + (2 * n + 3)) + n),
      let H0 :=
        LayeredCircuit.single (placed1 Gate.hadamard (0 : Fin ((1 + (2 * n + 3)) + n))) (by simp)
      let U_lin := (H0.append U_ctrl).append H0
      U_ctrl.depth ≤ 342 * Nat.clog 2 n + 296 ∧
      U_ctrl.size ≤ 225 * n + 201 ∧
      U_lin.depth ≤ 342 * Nat.clog 2 n + 298 ∧
      U_lin.size ≤ 225 * n + 203 ∧
      IsIsoSPUE U_ctrl.toCLM (stateProjIso (plusZeroState (2 * n + 3)))
        ((overlapProb n : ℂ) • matrixToCLM (linearOp n)) ∧
      IsIsoSPUE U_lin.toCLM (stateProjIso (zeroKet (1 + (2 * n + 3))))
        ((overlapProb n : ℂ) • matrixToCLM (linearOp n)) ∧
      ((3 : ℝ) / 2 ≤ (overlapProb n)⁻¹ ∧ (overlapProb n)⁻¹ ≤ 3) := by
  rcases cor_circuitPsi n hn with ⟨Ψ, hΨd, hΨs, hΨeval⟩
  have hp0 : 0 ≤ overlapProb n := overlapProb_nonneg n
  have hp_lo : (1 : ℝ) / 3 ≤ overlapProb n := overlapProb_ge_one_third hn
  have hp_hi : overlapProb n ≤ (2 : ℝ) / 3 := overlapProb_le_two_thirds hn
  have hΨ' : Ψ.eval (zeroKet ((n + 1) + 2)) =
      withZeroAnc (((Real.sqrt (overlapProb n) : ℝ) : ℂ) • withFlag (betaState n) true +
        ((Real.sqrt (1 - overlapProb n) : ℝ) : ℂ) • withFlag (gammaState n) false) 2 := by
    rw [zeroKet_eq_ket, ← psiState_eq hn]; exact hΨeval
  rcases exists_spue_linear_from_prep (k := 2) hn hp0 (by linarith) (norm_gammaState hn) Ψ hΨ' with
    ⟨U_ctrl, hcd, hcs, hld, hls, hS1, hS2⟩
  have hnorm_bounds : (3 : ℝ) / 2 ≤ (overlapProb n)⁻¹ ∧ (overlapProb n)⁻¹ ≤ 3 := by
    have hpos : 0 < overlapProb n := by linarith
    constructor
    · rw [le_inv_comm₀ (by norm_num) hpos]; linarith
    · rw [inv_le_comm₀ hpos (by norm_num)]; linarith
  rcases exists_spue_linear_castAnc (a₂ := 2 * n + 3)
      (dc := 342 * Nat.clog 2 n + 296) (sc := 225 * n + 201)
      (dl := 342 * Nat.clog 2 n + 298) (sl := 225 * n + 203) (by omega)
      ⟨U_ctrl, by omega, by omega, by omega, by omega, hS1, hS2⟩ with
    ⟨U_ctrl', hcd', hcs', hld', hls', hS1', hS2'⟩
  exact ⟨U_ctrl', hcd', hcs', hld', hls', hS1', hS2', hnorm_bounds⟩

end

end Papers.arxiv_2603_16527
