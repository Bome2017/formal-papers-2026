module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.Gadgets
public import Papers.arxiv_2601_03243.NekomataParity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clean Exact Weight Computation (`EX_k`) from Fanout

Phase-estimation construction of clean exact Hamming-weight circuits `EX_k` from clean fanout and
a small `AND_{⌊log₂ m⌋ + 1}` circuit (`arXiv:2601.03243`, Appendix A, proof of Fact
`fct:polylog_sym_in_ac0_polylog`; Høyer–Špalek, Takahashi–Tani).

## Main results

* `Papers.arxiv_2601_03243.exactWeight_of_fanout`: clean exact `EX_k` from fanout and small `AND`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-! ### Dyadic Phase Detection for Exact Hamming Weight -/

/-- If `w ≠ k` with `0 ≤ w, k ≤ m` (`m ≥ 1`), then there exists `t : Fin (Nat.log 2 m + 1)` such
that `exp (i * π * (w - k) / 2^t) = -1`. -/
private theorem exp_pi_mul_sub_div_two_pow_eq_neg_one {m k w : ℕ}
    (hm : 1 ≤ m) (hk : k ≤ m) (hw : w ≤ m) (hne : w ≠ k) :
    ∃ t : Fin (Nat.log 2 m + 1),
      Complex.exp (((Real.pi * ((w : ℝ) - (k : ℝ)) / (2 : ℝ) ^ t.1 : ℝ) : ℂ) * Complex.I) = -1 := by
  let d : ℕ := if k ≤ w then w - k else k - w
  have hd_pos : 0 < d := by
    dsimp only [d]; split_ifs <;> omega
  have hd_le : d ≤ m := by
    dsimp only [d]; split_ifs <;> omega
  let t : ℕ := Nat.factorization d 2
  have h2t_dvd : 2 ^ t ∣ d := Nat.ordProj_dvd d 2
  have h2t_le : 2 ^ t ≤ m := (Nat.le_of_dvd hd_pos h2t_dvd).trans hd_le
  have ht_le : t ≤ Nat.log 2 m :=
    (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mpr h2t_le
  obtain ⟨v, hv⟩ := h2t_dvd
  have hv_odd : Odd v := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    obtain ⟨u, hu⟩ := heven
    have h2t1 : 2 ^ (t + 1) ∣ d := ⟨u, by rw [hv, hu, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd_pos.ne').mp h2t1
    dsimp only [t] at hle; omega
  obtain ⟨q, hq⟩ := hv_odd
  refine ⟨⟨t, Nat.lt_succ_of_le ht_le⟩, ?_⟩
  have h2t_ne : (2 : ℝ) ^ t ≠ 0 := by positivity
  have hexp_odd : Complex.exp (((Real.pi * (2 * (q : ℝ) + 1) : ℝ) : ℂ) * Complex.I) = -1 := by
    have harg : (((Real.pi * (2 * (q : ℝ) + 1) : ℝ) : ℂ) * Complex.I) =
        (q : ℕ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
      Complex.exp_pi_mul_I]
  rcases le_total k w with hle | hle
  · have hd_eq : (w : ℝ) - (k : ℝ) = (2 : ℝ) ^ t * (2 * (q : ℝ) + 1) := by
      have hd_nat : d = w - k := by dsimp only [d]; rw [ite_eq_left hle]
      have hnat : w - k = 2 ^ t * (2 * q + 1) := by rw [← hd_nat, hv, hq]
      have hcast : ((w - k : ℕ) : ℝ) = (w : ℝ) - (k : ℝ) := Nat.cast_sub hle
      rw [← hcast, hnat]; push_cast; ring
    have hdiv : Real.pi * ((w : ℝ) - (k : ℝ)) / (2 : ℝ) ^ t = Real.pi * (2 * (q : ℝ) + 1) := by
      rw [hd_eq]; field_simp [h2t_ne]
    rw [hdiv]; exact hexp_odd
  · have hd_eq : (w : ℝ) - (k : ℝ) = -((2 : ℝ) ^ t * (2 * (q : ℝ) + 1)) := by
      have hnot : ¬(k ≤ w) := by omega
      have hd_nat : d = k - w := by dsimp only [d]; rw [ite_eq_right hnot]
      have hnat : k - w = 2 ^ t * (2 * q + 1) := by rw [← hd_nat, hv, hq]
      have hcast : ((k - w : ℕ) : ℝ) = (k : ℝ) - (w : ℝ) := Nat.cast_sub hle
      have : (k : ℝ) - (w : ℝ) = (2 : ℝ) ^ t * (2 * (q : ℝ) + 1) := by
        rw [← hcast, hnat]; push_cast; ring
      linarith
    have hdiv : Real.pi * ((w : ℝ) - (k : ℝ)) / (2 : ℝ) ^ t = -(Real.pi * (2 * (q : ℝ) + 1)) := by
      rw [hd_eq]; field_simp [h2t_ne]
    rw [hdiv, Complex.ofReal_neg, neg_mul, Complex.exp_neg, hexp_odd]
    norm_num

/-- Helper: apply a single-qubit gate `U` on wire `j` using `singleLayer`, so `IsOver B` requires
only `⟨1, U⟩ ∈ B`. -/
private noncomputable def oneQubit {N : ℕ} (U : Gate 1) (j : Fin N) : LayeredCircuit N :=
  (singleLayer (fun _ : Fin 1 => U)).mapWires ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩

private theorem oneQubit_isOver {N : ℕ} {B : Set (Σ k, Gate k)} (U : Gate 1) (j : Fin N)
    (hU : (⟨1, U⟩ : Σ k, Gate k) ∈ B) : (oneQubit U j).IsOver B :=
  LayeredCircuit.isOver_mapWires _ (singleLayer_isOver _ fun _ => hU)

private theorem oneQubit_depth {N : ℕ} (U : Gate 1) (j : Fin N) : (oneQubit U j).depth = 1 := by
  simp [oneQubit, singleLayer_depth]

private theorem oneQubit_gateCount {N : ℕ} (U : Gate 1) (j : Fin N) :
    (oneQubit U j).gateCount = 1 := by
  simp [oneQubit, singleLayer_gateCount]

private theorem oneQubit_eval_ket {N : ℕ} (U : Gate 1) (j : Fin N) (x : Fin N → Bool) :
    (oneQubit U j).eval (ket x) =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) (fun _ => x j) •
          ket (Function.update x j false) +
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) (fun _ => x j) •
          ket (Function.update x j true) := by
  let e : Fin 1 ↪ Fin N := ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩
  have hk : ket x = embedState e x (ket (fun _ : Fin 1 => x j)) := by
    rw [embedState_ket]; congr 1; funext q
    by_cases hq : q = j
    · rw [hq]; have : j = e 0 := rfl; rw [this, glue_apply_emb]
    · rw [glue_of_not e _ _ (fun i hi => hq hi.symm)]
  rw [hk, oneQubit, LayeredCircuit.eval_mapWires_embedState]
  have h1 : (singleLayer (fun _ : Fin 1 => U)).eval (ket (fun _ : Fin 1 => x j)) =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) (fun _ => x j) •
          ket (fun _ : Fin 1 => false) +
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) (fun _ => x j) •
          ket (fun _ : Fin 1 => true) := by
    ext y
    rw [singleLayer_eval_ket_apply]
    simp only [Fin.prod_univ_one, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ket_apply]
    have hy0 : (fun _ : Fin 1 => y 0) = y := funext fun i => by fin_cases i; rfl
    rw [hy0]
    cases hy : y 0
    · have hfl : y = fun _ => false := funext fun i => by fin_cases i; exact hy
      have hne : y ≠ fun _ => true := fun h => by have := congrFun h 0; simp [hy] at this
      rw [ite_eq_left hfl, ite_eq_right hne, hfl]; ring
    · have htr : y = fun _ => true := funext fun i => by fin_cases i; exact hy
      have hne : y ≠ fun _ => false := fun h => by have := congrFun h 0; simp [hy] at this
      rw [ite_eq_right hne, ite_eq_left htr, htr]; ring
  rw [h1, map_add, map_smul, map_smul, embedState_ket, embedState_ket]
  have hgl (b : Bool) : glue e (fun _ : Fin 1 => b) x = Function.update x j b := by
    funext q
    by_cases hq : q = j
    · rw [hq]; have : j = e 0 := rfl; rw [this, glue_apply_emb, Function.update_self]
    · rw [glue_of_not e _ _ (fun i hi => hq hi.symm), Function.update_of_ne hq]
  rw [hgl false, hgl true]

/-- Helper: `concat (A ++ B)` evaluates sequentially. -/
private theorem concat_append_eval {N : ℕ} (A B : List (LayeredCircuit N)) (ψ : Qubits N) :
    (LayeredCircuit.concat (A ++ B)).eval ψ =
      (LayeredCircuit.concat B).eval ((LayeredCircuit.concat A).eval ψ) := by
  induction A generalizing ψ with
  | nil => simp
  | cons a A ih => simp [ih]

/-- Helper: build the single-scale phase-estimation block `phiBlock` on `m + (m + aM)` qubits
that maps `|x, 0^m, 0^{aM}⟩` to `coeff0 |x, 0^m, 0^{aM}⟩ + coeff1 |x, 1 0^{m-1}, 0^{aM}⟩`
at scale `θt = π / 2^t`. -/
private theorem exists_phiBlock {B : Set (Σ k, Gate k)}
    (h1 : ∀ U : Gate 1, (⟨1, U⟩ : Σ k, Gate k) ∈ B)
    {m k aM : ℕ} (hm : 1 ≤ m)
    (C_fanM : LayeredCircuit ((m - 1) + 1 + aM)) (hFMB : C_fanM.IsOver B)
    (hFM : CleanFanout C_fanM)
    (θt : ℝ) (CP : LayeredCircuit 2) (hCPB : CP.IsOver B) (hCPd : CP.depth ≤ 4)
    (hCPg : CP.gateCount ≤ 5)
    (hCPeval : ∀ y : Fin 2 → Bool,
      CP.eval (ket y) = (if y 0 && y 1 then Complex.exp (θt * Complex.I) else 1) • ket y) :
    ∃ Φ : LayeredCircuit (m + (m + aM)),
      Φ.IsOver B ∧ Φ.depth ≤ 2 * C_fanM.depth + 8 ∧ Φ.gateCount ≤ 2 * C_fanM.gateCount + 5 * m + 4 ∧
      ∀ x : BitString m,
        Φ.eval (ket (joinBits (n := m) (m := m + aM) x (zeroStr (m + aM)))) =
          ((1 - Complex.exp ((((weight x : ℝ) - (k : ℝ)) * θt : ℝ) * Complex.I)) / 2) •
            ket (joinBits (n := m) (m := m + aM) x (zeroStr (m + aM))) +
          ((1 + Complex.exp ((((weight x : ℝ) - (k : ℝ)) * θt : ℝ) * Complex.I)) / 2) •
            ket (Function.update (joinBits (n := m) (m := m + aM) x (zeroStr (m + aM)))
              ⟨m, by omega⟩ true) := by
  let blkW : ℕ := m + (m + aM)
  let eFM : Fin ((m - 1) + 1 + aM) ↪ Fin blkW :=
    ⟨fun i => ⟨m + i.1, by dsimp only [blkW]; omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let eCP (j : Fin m) : Fin 2 ↪ Fin blkW :=
    ⟨fun s => if s = 0 then ⟨j.1, by dsimp only [blkW]; omega⟩
      else ⟨m + j.1, by dsimp only [blkW]; omega⟩,
     fun a b h => by
      fin_cases a <;> fin_cases b
      · rfl
      · have hv := congrArg Fin.val h; change j.1 = m + j.1 at hv; omega
      · have hv := congrArg Fin.val h; change m + j.1 = j.1 at hv; omega
      · rfl⟩
  have hCP_disj : ((List.finRange m).map fun j => CP.mapWires (eCP j)).Pairwise
      (fun C₁ C₂ => ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange m).imp fun {j₁ j₂} hj =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
        have hv := congrArg Fin.val heq
        fin_cases a <;> fin_cases b
        · change j₁.1 = j₂.1 at hv; exact hj (Fin.ext hv)
        · change j₁.1 = m + j₂.1 at hv; omega
        · change m + j₁.1 = j₂.1 at hv; omega
        · change m + j₁.1 = m + j₂.1 at hv; exact hj (Fin.ext (by omega))) _ _
  let qm : Fin blkW := ⟨m, by dsimp only [blkW]; omega⟩
  let gH0 : LayeredCircuit blkW := oneQubit Gate.hadamard qm
  let gPh0 : LayeredCircuit blkW := oneQubit (phaseGate (-(k : ℝ) * θt)) qm
  let gFM : LayeredCircuit blkW := C_fanM.mapWires eFM
  let gCP : LayeredCircuit blkW :=
    LayeredCircuit.parallel ((List.finRange m).map fun j => CP.mapWires (eCP j)) hCP_disj
  let gX0 : LayeredCircuit blkW := oneQubit Gate.not qm
  let Φ : LayeredCircuit blkW :=
    (((((gH0.comp gPh0).comp gFM).comp gCP).comp gFM).comp gH0).comp gX0
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · exact LayeredCircuit.isOver_comp (LayeredCircuit.isOver_comp (LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp (LayeredCircuit.isOver_comp (LayeredCircuit.isOver_comp
        (oneQubit_isOver _ _ (h1 _)) (oneQubit_isOver _ _ (h1 _)))
        (LayeredCircuit.isOver_mapWires eFM hFMB))
        (LayeredCircuit.isOver_parallel _ hCP_disj fun D hD => by
          rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
          exact LayeredCircuit.isOver_mapWires _ hCPB))
        (LayeredCircuit.isOver_mapWires eFM hFMB))
        (oneQubit_isOver _ _ (h1 _)))
        (oneQubit_isOver _ _ (h1 _))
  · have hcp : gCP.depth ≤ 4 :=
      LayeredCircuit.depth_parallel_le _ hCP_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact hCPd
    simp only [Φ, gH0, gPh0, gFM, gX0, LayeredCircuit.depth_comp, oneQubit_depth,
      LayeredCircuit.depth_mapWires]
    omega
  · have hcp : gCP.gateCount ≤ 5 * m := by
      dsimp only [gCP]
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      calc ((List.finRange m).map (LayeredCircuit.gateCount ∘ fun j => CP.mapWires (eCP j))).sum
          ≤ ((List.finRange m).map fun _ => 5).sum := by
            refine List.sum_le_sum fun j _ => ?_
            simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]; exact hCPg
        _ = 5 * m := by simp [Nat.mul_comm]
    simp only [Φ, gH0, gPh0, gFM, gX0, LayeredCircuit.gateCount_comp, oneQubit_gateCount,
      LayeredCircuit.gateCount_mapWires]
    omega
  · intro x
    let st0 : Fin blkW → Bool := joinBits (n := m) (m := m + aM) x (zeroStr (m + aM))
    let st1 : Fin blkW → Bool := Function.update st0 qm true
    let stAll : Fin blkW → Bool := fun q =>
      if h1' : q.1 < m then x ⟨q.1, h1'⟩
      else if q.1 < m + m then true else false
    have hst0_m : st0 qm = false := by
      have heq : qm = Fin.natAdd m ⟨0, by omega⟩ := Fin.ext (by simp [qm])
      rw [heq]; dsimp only [st0]; rw [joinBits_natAdd, zeroStr_apply]
    have hst0_upd_f : Function.update st0 qm false = st0 :=
      Function.update_eq_self_iff.mpr hst0_m.symm
    have hst1_upd_f : Function.update st1 qm false = st0 := by
      funext q; by_cases hq : q = qm
      · subst hq; simp [hst0_m]
      · dsimp only [st1]; simp [Function.update_of_ne hq]
    have hst1_upd_t : Function.update st1 qm true = st1 := by
      funext q; by_cases hq : q = qm
      · subst hq; dsimp only [st1]; simp
      · dsimp only [st1]; simp [Function.update_of_ne hq]
    have hH_st0 : gH0.eval (ket st0) =
        ((Real.sqrt 2 : ℂ)⁻¹) • ket st0 + ((Real.sqrt 2 : ℂ)⁻¹) • ket st1 := by
      dsimp only [gH0]
      rw [oneQubit_eval_ket, hst0_m]
      simp [Gate.hadamard_apply, hst0_upd_f, st1]
    have hH_st1 : gH0.eval (ket st1) =
        ((Real.sqrt 2 : ℂ)⁻¹) • ket st0 + (-((Real.sqrt 2 : ℂ)⁻¹)) • ket st1 := by
      dsimp only [gH0]
      rw [oneQubit_eval_ket]
      have hst1_m : st1 qm = true := by dsimp only [st1]; simp
      rw [hst1_m]
      simp [Gate.hadamard_apply, hst1_upd_f, hst1_upd_t]
    have hPh_st0 : gPh0.eval (ket st0) = ket st0 := by
      dsimp only [gPh0]
      rw [oneQubit_eval_ket, hst0_m]
      simp [phaseGate_apply, hst0_upd_f]
    have hPh_st1 : gPh0.eval (ket st1) =
      Complex.exp ((-(k : ℝ) * θt : ℝ) * Complex.I) • ket st1 := by
      dsimp only [gPh0]
      rw [oneQubit_eval_ket]
      have hst1_m : st1 qm = true := by dsimp only [st1]; simp
      rw [hst1_m]
      simp [phaseGate_apply, hst1_upd_t]
    have hX_st0 : gX0.eval (ket st0) = ket st1 := by
      dsimp only [gX0]
      rw [oneQubit_eval_ket, hst0_m]
      have hnot (b c : Bool) :
          (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) (fun _ => c) =
            if b = !c then 1 else 0 := by
        simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
        exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
      rw [hnot false false, hnot true false]; simp [st1]
    have hX_st1 : gX0.eval (ket st1) = ket st0 := by
      dsimp only [gX0]
      rw [oneQubit_eval_ket]
      have hst1_m : st1 qm = true := by dsimp only [st1]; simp
      rw [hst1_m]
      have hnot (b c : Bool) :
          (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) (fun _ => c) =
            if b = !c then 1 else 0 := by
        simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
        exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
      rw [hnot false true, hnot true true]; simp [hst1_upd_f]
    have hFM_act : ∀ (b : Bool) (u : Fin (m - 1) → Bool),
        gFM.eval (ket (glue eFM (joinBits (Fin.cons b u) (zeroStr aM)) st0)) =
          ket (glue eFM (joinBits (Fin.cons b (fun i => u i ^^ b)) (zeroStr aM)) st0) := by
      intro b u
      dsimp only [gFM]
      rw [← embedState_ket, LayeredCircuit.eval_mapWires_embedState,
        ← LayeredCircuit.run_eq_eval_ket, cleanFanout_iff.mp hFM b u, embedState_ket]
    have hglue0 : glue eFM (joinBits (Fin.cons false (zeroStr (m - 1))) (zeroStr aM)) st0 =
        st0 := by
      funext q
      by_cases hmem : ∃ i : Fin ((m - 1) + 1 + aM), eFM i = q
      · obtain ⟨i, rfl⟩ := hmem
        rw [glue_apply_emb]
        have hnat : eFM i = Fin.natAdd m ⟨i.1, by omega⟩ := Fin.ext rfl
        rw [hnat]; simp only [st0, joinBits_natAdd, zeroStr_apply]
        by_cases hi : i.1 < (m - 1) + 1
        · have hi' : i = Fin.castAdd aM ⟨i.1, hi⟩ := Fin.ext rfl
          rw [hi', joinBits_castAdd]
          by_cases hi0 : i.1 = 0
          · have : (⟨i.1, hi⟩ : Fin ((m - 1) + 1)) = 0 := Fin.ext hi0
            rw [this, Fin.cons_zero]
          · have : (⟨i.1, hi⟩ : Fin ((m - 1) + 1)) = Fin.succ ⟨i.1 - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [this, Fin.cons_succ]; simp
        · have hi' : i = Fin.natAdd ((m - 1) + 1) ⟨i.1 - ((m - 1) + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hi', joinBits_natAdd]; simp
      · rw [glue_of_not eFM _ _ (forall_not_of_not_exists hmem)]
    have hglue1 : glue eFM (joinBits (Fin.cons true (zeroStr (m - 1))) (zeroStr aM)) st0 = st1 := by
      funext q
      by_cases hmem : ∃ i : Fin ((m - 1) + 1 + aM), eFM i = q
      · obtain ⟨i, rfl⟩ := hmem
        rw [glue_apply_emb]
        by_cases hi0 : i.1 = 0
        · have hqm : eFM i = qm := Fin.ext (by change m + i.1 = m; omega)
          have hi' : i = Fin.castAdd aM 0 := Fin.ext (by simp [hi0])
          dsimp only [st1]
          rw [hqm, Function.update_self, hi', joinBits_castAdd, Fin.cons_zero]
        · have hne : eFM i ≠ qm := fun h => by
            have hv := congrArg Fin.val h; change m + i.1 = m at hv; omega
          dsimp only [st1]
          rw [Function.update_of_ne hne]
          have hnat : eFM i = Fin.natAdd m ⟨i.1, by omega⟩ := Fin.ext rfl
          rw [hnat]; simp only [st0, joinBits_natAdd, zeroStr_apply]
          by_cases hi : i.1 < (m - 1) + 1
          · have hi' : i = Fin.castAdd aM ⟨i.1, hi⟩ := Fin.ext rfl
            have his : (⟨i.1, hi⟩ : Fin ((m - 1) + 1)) = Fin.succ ⟨i.1 - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hi', joinBits_castAdd, his, Fin.cons_succ]; simp
          · have hi' : i = Fin.natAdd ((m - 1) + 1) ⟨i.1 - ((m - 1) + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hi', joinBits_natAdd]; simp
      · rw [glue_of_not eFM _ _ (forall_not_of_not_exists hmem)]
        have hne : q ≠ qm := fun h => by
          subst h; exact hmem ⟨0, Fin.ext (by change m + 0 = m; omega)⟩
        dsimp only [st1]
        rw [Function.update_of_ne hne]
    have hglueAll :
        glue eFM (joinBits (Fin.cons true (fun _ : Fin (m - 1) => true)) (zeroStr aM)) st0 =
          stAll := by
      funext q
      by_cases hqm : q.1 < m
      · have hnot : ∀ i : Fin ((m - 1) + 1 + aM), eFM i ≠ q := fun i hi => by
          have hv := congrArg Fin.val hi; change m + i.1 = q.1 at hv; omega
        rw [glue_of_not eFM _ _ hnot]
        have hcast : q = Fin.castAdd (m + aM) ⟨q.1, hqm⟩ := Fin.ext rfl
        rw [hcast]; dsimp only [st0, stAll]
        rw [joinBits_castAdd, dite_eq_left (by simpa using hqm)]; rfl
      · have hmem : q = eFM ⟨q.1 - m, by dsimp only [blkW] at *; omega⟩ :=
          Fin.ext (by change q.1 = m + (q.1 - m); omega)
        rw [hmem, glue_apply_emb]
        dsimp only [stAll]
        have h1' : ¬((eFM ⟨q.1 - m, by dsimp only [blkW] at *; omega⟩ : ℕ) < m) := by
          change ¬(m + (q.1 - m) < m); omega
        rw [dite_eq_right h1']
        by_cases h2' : q.1 < m + m
        · have h2'' : (eFM ⟨q.1 - m, by dsimp only [blkW] at *; omega⟩ : ℕ) < m + m := by
            change m + (q.1 - m) < m + m; omega
          rw [ite_eq_left h2'']
          have hi' : (⟨q.1 - m, by dsimp only [blkW] at *; omega⟩ : Fin ((m - 1) + 1 + aM)) =
              Fin.castAdd aM ⟨q.1 - m, by omega⟩ := Fin.ext rfl
          rw [hi', joinBits_castAdd]
          by_cases h0 : q.1 - m = 0
          · have : (⟨q.1 - m, by omega⟩ : Fin ((m - 1) + 1)) = 0 := Fin.ext h0
            rw [this, Fin.cons_zero]
          · have : (⟨q.1 - m, by omega⟩ : Fin ((m - 1) + 1)) =
                Fin.succ ⟨q.1 - m - 1, by omega⟩ := Fin.ext (by simp; omega)
            rw [this, Fin.cons_succ]
        · have h2'' : ¬((eFM ⟨q.1 - m, by dsimp only [blkW] at *; omega⟩ : ℕ) < m + m) := by
            change ¬(m + (q.1 - m) < m + m); omega
          rw [ite_eq_right h2'']
          have hi' : (⟨q.1 - m, by dsimp only [blkW] at *; omega⟩ : Fin ((m - 1) + 1 + aM)) =
              Fin.natAdd ((m - 1) + 1) ⟨q.1 - m - ((m - 1) +
                1), by dsimp only [blkW] at *; omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hi', joinBits_natAdd]; simp
    have hFM_st0 : gFM.eval (ket st0) = ket st0 := by
      have h := hFM_act false (zeroStr (m - 1))
      have hxor : (fun i : Fin (m - 1) => zeroStr (m - 1) i ^^ false) = zeroStr (m - 1) := by
        funext i; simp
      rw [hxor, hglue0] at h; exact h
    have hFM_st1 : gFM.eval (ket st1) = ket stAll := by
      have h := hFM_act true (zeroStr (m - 1))
      have hxor : (fun i : Fin (m - 1) => zeroStr (m - 1) i ^^ true) = fun _ => true := by
        funext i; simp
      rw [hxor, hglue1, hglueAll] at h; exact h
    have hFM_stAll : gFM.eval (ket stAll) = ket st1 := by
      have h := hFM_act true (fun _ : Fin (m - 1) => true)
      have hxor : (fun _ : Fin (m - 1) => true ^^ true) = zeroStr (m - 1) := by funext i; simp
      rw [hxor, hglueAll, hglue1] at h; exact h
    have hCP_ket : ∀ y : Fin blkW → Bool,
        gCP.eval (ket y) =
          (∏ j : Fin m,
            if y ⟨j.1, by dsimp only [blkW]; omega⟩ && y ⟨m + j.1, by dsimp only [blkW]; omega⟩
            then Complex.exp (θt * Complex.I) else 1) • ket y := by
      intro y
      dsimp only [gCP]
      rw [LayeredCircuit.eval_parallel]
      have hlist : ∀ (L : List (Fin m)),
          (LayeredCircuit.concat (L.map fun j => CP.mapWires (eCP j))).eval (ket y) =
            (L.map fun j =>
              if y ⟨j.1, by dsimp only [blkW]; omega⟩ && y ⟨m + j.1, by dsimp only [blkW]; omega⟩
              then Complex.exp (θt * Complex.I) else 1).prod • ket y := by
        intro L
        induction L with
        | nil => simp
        | cons j L ih =>
          rw [List.map_cons, LayeredCircuit.concat_cons, LayeredCircuit.eval_comp]
          have hstep : (CP.mapWires (eCP j)).eval (ket y) =
              (if y ⟨j.1, by dsimp only [blkW]; omega⟩ && y ⟨m + j.1, by dsimp only [blkW]; omega⟩
               then Complex.exp (θt * Complex.I) else 1) • ket y := by
            have hk : ket y = embedState (eCP j) y (ket (y ∘ eCP j)) := by
              rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl (eCP j) y)]
            rw [hk, LayeredCircuit.eval_mapWires_embedState, hCPeval,
              map_smul, embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl (eCP j) y)]
            rfl
          rw [hstep, map_smul, ih, smul_smul, List.map_cons, List.prod_cons]
      rw [hlist (List.finRange m), Finset.prod_eq_multiset_prod]
      rfl
    have hCP_st0 : gCP.eval (ket st0) = ket st0 := by
      rw [hCP_ket]
      have hp : (∏ j : Fin m,
          if st0 ⟨j.1, by dsimp only [blkW]; omega⟩ && st0 ⟨m + j.1, by dsimp only [blkW]; omega⟩
          then Complex.exp (θt * Complex.I) else 1) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        have hnat : (⟨m + j.1, by dsimp only [blkW]; omega⟩ : Fin blkW) =
            Fin.natAdd m ⟨j.1, by omega⟩ := Fin.ext rfl
        have h0 : st0 ⟨m + j.1, by dsimp only [blkW]; omega⟩ = false := by
          rw [hnat]; dsimp only [st0]; rw [joinBits_natAdd, zeroStr_apply]
        rw [h0]; simp
      rw [hp, one_smul]
    have hCP_stAll : gCP.eval (ket stAll) =
        Complex.exp (((weight x : ℝ) * θt : ℝ) * Complex.I) • ket stAll := by
      rw [hCP_ket]
      congr 1
      have hterm : ∀ j : Fin m,
          (if stAll ⟨j.1, by dsimp only [blkW]; omega⟩ &&
              stAll ⟨m + j.1, by dsimp only [blkW]; omega⟩
           then Complex.exp (θt * Complex.I) else 1) =
          if x j = true then Complex.exp (θt * Complex.I) else 1 := fun j => by
        have h1' : ¬(m + j.1 < m) := by omega
        have h2' : m + j.1 < m + m := by omega
        simp [stAll, j.2, h1', h2']
      simp_rw [hterm]
      rw [← Finset.prod_filter, Finset.prod_const, ← weight, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have heval : Φ.eval (ket st0) =
        gX0.eval (gH0.eval (gFM.eval (gCP.eval (gFM.eval (gPh0.eval (gH0.eval (ket st0))))))) := by
      simp [Φ]
    rw [heval, hH_st0, map_add, map_smul, map_smul, hPh_st0, hPh_st1,
      map_add, map_smul, map_smul, map_smul, hFM_st0, hFM_st1,
      map_add, map_smul, map_smul, map_smul, hCP_st0, hCP_stAll,
      map_add, map_smul, map_smul, map_smul, map_smul, hFM_st0, hFM_stAll,
      map_add, map_smul, map_smul, map_smul, map_smul, hH_st0, hH_st1,
      map_add, map_smul, map_smul, map_smul, map_smul, map_add, map_smul, map_smul,
      map_add, map_smul, map_smul, hX_st0, hX_st1]
    have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
        intro h; rw [h, zero_mul] at hsq; norm_num at hsq
      field_simp [hne]; rw [sq]; exact hsq.symm
    have hexp_comb :
        Complex.exp (((weight x : ℝ) * θt : ℝ) * Complex.I) *
          Complex.exp ((-(k : ℝ) * θt : ℝ) * Complex.I) =
        Complex.exp ((((weight x : ℝ) - (k : ℝ)) * θt : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hc0 : (1 - Complex.exp ((((weight x : ℝ) - (k : ℝ)) * θt : ℝ) * Complex.I)) / 2 =
        (Real.sqrt 2 : ℂ)⁻¹ * (Complex.exp (((weight x : ℝ) * θt : ℝ) * Complex.I) *
          (Complex.exp ((-(k : ℝ) * θt : ℝ) * Complex.I) * (-((Real.sqrt 2 : ℂ)⁻¹)))) +
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by
      have : (Real.sqrt 2 : ℂ)⁻¹ * (Complex.exp (((weight x : ℝ) * θt : ℝ) * Complex.I) *
          (Complex.exp ((-(k : ℝ) * θt : ℝ) * Complex.I) * (-((Real.sqrt 2 : ℂ)⁻¹)))) +
          (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ =
          (1 - Complex.exp (((weight x : ℝ) * θt : ℝ) * Complex.I) *
            Complex.exp ((-(k : ℝ) * θt : ℝ) * Complex.I)) *
            ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
      rw [this, hexp_comb, hinv2]; ring
    have hc1 : (1 + Complex.exp ((((weight x : ℝ) - (k : ℝ)) * θt : ℝ) * Complex.I)) / 2 =
        (Real.sqrt 2 : ℂ)⁻¹ * (Complex.exp (((weight x : ℝ) * θt : ℝ) * Complex.I) *
          (Complex.exp ((-(k : ℝ) * θt : ℝ) * Complex.I) * (Real.sqrt 2 : ℂ)⁻¹)) +
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by
      have : (Real.sqrt 2 : ℂ)⁻¹ * (Complex.exp (((weight x : ℝ) * θt : ℝ) * Complex.I) *
          (Complex.exp ((-(k : ℝ) * θt : ℝ) * Complex.I) * (Real.sqrt 2 : ℂ)⁻¹)) +
          (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ =
          (1 + Complex.exp (((weight x : ℝ) * θt : ℝ) * Complex.I) *
            Complex.exp ((-(k : ℝ) * θt : ℝ) * Complex.I)) *
            ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
      rw [this, hexp_comb, hinv2]; ring
    rw [hc0, hc1]; module

private lemma ew_mul_add_lt {a b c d : ℕ} (hab : a < b) (hcd : c < d) : a * d + c < b * d := by
  have h1 := Nat.mul_le_mul_right d (show a + 1 ≤ b by omega); rw [add_mul, one_mul] at h1; omega

private lemma ew_mul_add_lt' {a b c d : ℕ} (hab : a < b) (hcd : c < d) : a * d + c < d * b := by
  rw [mul_comm d b]; exact ew_mul_add_lt hab hcd

private def ewCopyPos (m r aR aM aAnd : ℕ) (t : Fin (r + 1)) (j : Fin m) :
    Fin (m + (m * r + m * aR + (r + 1) * (m + aM) + aAnd) + 1) :=
  if ht : t.1 = 0 then ⟨j.1, by omega⟩
  else ⟨m + (t.1 - 1) * m + j.1, by
    have := ew_mul_add_lt' (by omega : t.1 - 1 < r) j.2; omega⟩

private def ewFanX (m r aR aM aAnd : ℕ) (j : Fin m) :
    Fin (r + 1 + aR) ↪ Fin (m + (m * r + m * aR + (r + 1) * (m + aM) + aAnd) + 1) :=
  ⟨fun s =>
    if h0 : s.1 = 0 then ⟨j.1, by omega⟩
    else if h1' : s.1 < r + 1 then ⟨m + (s.1 - 1) * m + j.1, by
      have := ew_mul_add_lt' (by omega : s.1 - 1 < r) j.2; omega⟩
    else ⟨m + m * r + j.1 * aR + (s.1 - (r + 1)), by
      have := ew_mul_add_lt j.2 (by omega : s.1 - (r + 1) < aR); omega⟩,
   fun a b h => by
    have hv := congrArg Fin.val h; dsimp only at hv
    have hm : 0 < m := Nat.zero_lt_of_lt j.2
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · exact Fin.ext (by omega)
    · simp only [ha0, hb0, ↓reduceDIte] at hv
      by_cases hb1 : b.1 < r + 1 <;> simp only [hb1, ↓reduceDIte] at hv <;> omega
    · simp only [ha0, hb0, ↓reduceDIte] at hv
      by_cases ha1 : a.1 < r + 1 <;> simp only [ha1, ↓reduceDIte] at hv <;> omega
    · simp only [ha0, hb0, ↓reduceDIte] at hv
      by_cases ha1 : a.1 < r + 1 <;> by_cases hb1 : b.1 < r + 1
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        have h0 : (a.1 - 1) * m + j.1 = (b.1 - 1) * m + j.1 := by omega
        rw [mul_comm _ m, mul_comm _ m] at h0
        have hq := congrArg (· / m) h0
        rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.2] at hq
        exact Fin.ext (by omega)
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        have := ew_mul_add_lt' (by omega : a.1 - 1 < r) j.2; omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        have := ew_mul_add_lt' (by omega : b.1 - 1 < r) j.2; omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv; exact Fin.ext (by omega)⟩

private def ewPhi (m r aR aM aAnd : ℕ) (t : Fin (r + 1)) :
    Fin (m + (m + aM)) ↪ Fin (m + (m * r + m * aR + (r + 1) * (m + aM) + aAnd) + 1) :=
  ⟨fun s =>
    if hs : s.1 < m then ewCopyPos m r aR aM aAnd t ⟨s.1, hs⟩
    else ⟨m + m * r + m * aR + t.1 * (m + aM) + (s.1 - m), by
      have := ew_mul_add_lt t.2 (by omega : s.1 - m < m + aM); omega⟩,
   fun a b h => by
    have hv := congrArg Fin.val h; dsimp only at hv
    by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
    · simp only [ha, hb, ↓reduceDIte, ewCopyPos] at hv
      by_cases ht : t.1 = 0 <;> simp only [ht, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceDIte, ewCopyPos] at hv
      by_cases ht : t.1 = 0 <;> simp only [ht, ↓reduceDIte] at hv
      · omega
      · have := ew_mul_add_lt' (by omega : t.1 - 1 < r) ha; omega
    · simp only [ha, hb, ↓reduceDIte, ewCopyPos] at hv
      by_cases ht : t.1 = 0 <;> simp only [ht, ↓reduceDIte] at hv
      · omega
      · have := ew_mul_add_lt' (by omega : t.1 - 1 < r) hb; omega
    · simp only [ha, hb, ↓reduceDIte] at hv; exact Fin.ext (by omega)⟩

private def ewAnd (m r aR aM aAnd : ℕ) (hm : 1 ≤ m) :
    Fin ((r + 1) + aAnd + 1) ↪ Fin (m + (m * r + m * aR + (r + 1) * (m + aM) + aAnd) + 1) :=
  ⟨fun s =>
    if h1' : s.1 < r + 1 then ⟨m + m * r + m * aR + s.1 * (m + aM), by
      have := ew_mul_add_lt h1' (by omega : 0 < m + aM); omega⟩
    else if h2' : s.1 < (r + 1) + aAnd then
      ⟨m + m * r + m * aR + (r + 1) * (m + aM) + (s.1 - (r + 1)), by omega⟩
    else Fin.last (m + (m * r + m * aR + (r + 1) * (m + aM) + aAnd)),
   fun a b h => by
    have hv := congrArg Fin.val h; dsimp only at hv
    have hpos : 0 < m + aM := by omega
    by_cases ha1 : a.1 < r + 1 <;> by_cases hb1 : b.1 < r + 1
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos (by omega))
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      have := ew_mul_add_lt ha1 hpos
      by_cases hb2 : b.1 < (r + 1) + aAnd <;> simp only [hb2, ↓reduceDIte, Fin.val_last] at hv <;>
        omega
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      have := ew_mul_add_lt hb1 hpos
      by_cases ha2 : a.1 < (r + 1) + aAnd <;> simp only [ha2, ↓reduceDIte, Fin.val_last] at hv <;>
        omega
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      by_cases ha2 : a.1 < (r + 1) + aAnd <;> by_cases hb2 : b.1 < (r + 1) + aAnd <;>
        simp only [ha2, hb2, ↓reduceDIte, Fin.val_last] at hv
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)⟩

private theorem ewFanX_apply (m r aR aM aAnd : ℕ) (j : Fin m) (s : Fin (r + 1 + aR)) :
    ewFanX m r aR aM aAnd j s =
      if h0 : s.1 = 0 then ⟨j.1, by omega⟩
      else if h1' : s.1 < r + 1 then ⟨m + (s.1 - 1) * m + j.1, by
        have := ew_mul_add_lt' (by omega : s.1 - 1 < r) j.2; omega⟩
      else ⟨m + m * r + j.1 * aR + (s.1 - (r + 1)), by
        have := ew_mul_add_lt j.2 (by omega : s.1 - (r + 1) < aR); omega⟩ := rfl

private theorem ewPhi_apply (m r aR aM aAnd : ℕ) (t : Fin (r + 1)) (s : Fin (m + (m + aM))) :
    ewPhi m r aR aM aAnd t s =
      if hs : s.1 < m then ewCopyPos m r aR aM aAnd t ⟨s.1, hs⟩
      else ⟨m + m * r + m * aR + t.1 * (m + aM) + (s.1 - m), by
        have := ew_mul_add_lt t.2 (by omega : s.1 - m < m + aM); omega⟩ := rfl

private theorem ewAnd_apply (m r aR aM aAnd : ℕ) (hm : 1 ≤ m) (s : Fin ((r + 1) + aAnd + 1)) :
    ewAnd m r aR aM aAnd hm s =
      if h1' : s.1 < r + 1 then ⟨m + m * r + m * aR + s.1 * (m + aM), by
        have := ew_mul_add_lt h1' (by omega : 0 < m + aM); omega⟩
      else if h2' : s.1 < (r + 1) + aAnd then
        ⟨m + m * r + m * aR + (r + 1) * (m + aM) + (s.1 - (r + 1)), by omega⟩
      else Fin.last (m + (m * r + m * aR + (r + 1) * (m + aM) + aAnd)) := rfl

private theorem ewFanX_disj {m r aR aM aAnd : ℕ} (C_fanR : LayeredCircuit (r + 1 + aR)) :
    ((List.finRange m).map fun j => C_fanR.mapWires (ewFanX m r aR aM aAnd j)).Pairwise
      (fun C₁ C₂ => ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) := by
  rw [List.pairwise_map]
  exact (List.nodup_finRange m).imp fun {j₁ j₂} hj =>
    LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
      have hv := congrArg Fin.val heq; rw [ewFanX_apply, ewFanX_apply] at hv
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · simp only [ha0, hb0, ↓reduceDIte] at hv; exact hj (Fin.ext hv)
      · simp only [ha0, hb0, ↓reduceDIte] at hv
        by_cases hb1 : b.1 < r + 1 <;> simp only [hb1, ↓reduceDIte] at hv <;> omega
      · simp only [ha0, hb0, ↓reduceDIte] at hv
        by_cases ha1 : a.1 < r + 1 <;> simp only [ha1, ↓reduceDIte] at hv <;> omega
      · simp only [ha0, hb0, ↓reduceDIte] at hv
        by_cases ha1 : a.1 < r + 1 <;> by_cases hb1 : b.1 < r + 1
        · simp only [ha1, hb1, ↓reduceDIte] at hv
          have hmod := congrArg (· % m)
            (show (a.1 - 1) * m + j₁.1 = (b.1 - 1) * m + j₂.1 by omega)
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
          exact hj (Fin.ext hmod)
        · simp only [ha1, hb1, ↓reduceDIte] at hv
          have := ew_mul_add_lt' (by omega : a.1 - 1 < r) j₁.2; omega
        · simp only [ha1, hb1, ↓reduceDIte] at hv
          have := ew_mul_add_lt' (by omega : b.1 - 1 < r) j₂.2; omega
        · simp only [ha1, hb1, ↓reduceDIte] at hv
          have ha' : a.1 - (r + 1) < aR := by omega
          have hb' : b.1 - (r + 1) < aR := by omega
          have h0 : j₁.1 * aR + (a.1 - (r + 1)) = j₂.1 * aR + (b.1 - (r + 1)) := by omega
          rw [mul_comm j₁.1 aR, mul_comm j₂.1 aR] at h0
          have hq := congrArg (· / aR) h0
          rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb'] at hq
          exact hj (Fin.ext (by omega))) _ _

private theorem ewPhi_disj {m r aR aM aAnd : ℕ} (hm : 1 ≤ m)
    (phiBlock : Fin (r + 1) → LayeredCircuit (m + (m + aM))) :
    ((List.finRange (r + 1)).map fun t => (phiBlock t).mapWires (ewPhi m r aR aM aAnd t)).Pairwise
      (fun C₁ C₂ => ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) := by
  rw [List.pairwise_map]
  exact (List.nodup_finRange (r + 1)).imp fun {t₁ t₂} ht =>
    LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
      have hv := congrArg Fin.val heq; rw [ewPhi_apply, ewPhi_apply] at hv
      by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
      · simp only [ha, hb, ↓reduceDIte, ewCopyPos] at hv
        by_cases h1' : t₁.1 = 0 <;> by_cases h2' : t₂.1 = 0
        · exact ht (Fin.ext (by omega))
        · simp only [h1', h2', ↓reduceDIte] at hv; omega
        · simp only [h1', h2', ↓reduceDIte] at hv; omega
        · simp only [h1', h2', ↓reduceDIte] at hv
          have h0 : (t₁.1 - 1) * m + a.1 = (t₂.1 - 1) * m + b.1 := by omega
          rw [mul_comm _ m, mul_comm _ m] at h0
          have hq := congrArg (· / m) h0
          rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
            at hq
          exact ht (Fin.ext (by omega))
      · simp only [ha, hb, ↓reduceDIte, ewCopyPos] at hv
        by_cases h1' : t₁.1 = 0 <;> simp only [h1', ↓reduceDIte] at hv
        · omega
        · have := ew_mul_add_lt' (by omega : t₁.1 - 1 < r) ha; omega
      · simp only [ha, hb, ↓reduceDIte, ewCopyPos] at hv
        by_cases h2' : t₂.1 = 0 <;> simp only [h2', ↓reduceDIte] at hv
        · omega
        · have := ew_mul_add_lt' (by omega : t₂.1 - 1 < r) hb; omega
      · simp only [ha, hb, ↓reduceDIte] at hv
        have ha' : a.1 - m < m + aM := by omega
        have hb' : b.1 - m < m + aM := by omega
        have h0 : t₁.1 * (m + aM) + (a.1 - m) = t₂.1 * (m + aM) + (b.1 - m) := by omega
        rw [mul_comm t₁.1 (m + aM), mul_comm t₂.1 (m + aM)] at h0
        have hq := congrArg (· / (m + aM)) h0
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb'] at hq
        exact ht (Fin.ext (by omega))) _ _

/-- **General Clean Exact $\mathsf{EX}_k$ from Fanout and Small $\mathsf{AND}$**
(`arXiv:2601.03243`, proof of Fact `fct:polylog_sym_in_ac0_polylog` in Appendix A;
Høyer–Špalek, Takahashi–Tani):
for any inverse-closed gate set `B` containing all single-qubit gates and 2-qubit controlled-phase
circuits of depth `≤ 4` and gate count `≤ 5`, given clean fanout circuits `C_fanR` (degree
`r = ⌊log₂ m⌋`) and `C_fanM` (degree `m - 1`), and a clean `AND_{r+1}` circuit `C_and`, constructs
a clean circuit over `B` computing `EX_k` on `m ≥ 1` bits. -/
theorem exactWeight_of_fanout {B : Set (Σ k, Gate k)}
    (h1 : ∀ U : Gate 1, (⟨1, U⟩ : Σ k, Gate k) ∈ B)
    (hCP : ∀ θ : ℝ, ∃ CP : LayeredCircuit 2,
      CP.IsOver B ∧ CP.depth ≤ 4 ∧ CP.gateCount ≤ 5 ∧
      ∀ y : Fin 2 → Bool,
        CP.eval (ket y) = (if y 0 && y 1 then Complex.exp (θ * Complex.I) else 1) • ket y)
    (hBinv : LayeredCircuit.GateSetInvClosed B)
    {m k aR aM aAnd : ℕ} (hm : 1 ≤ m) (hk : k ≤ m)
    (C_fanR : LayeredCircuit (Nat.log 2 m + 1 + aR)) (hFRB : C_fanR.IsOver B)
    (hFR : CleanFanout C_fanR)
    (C_fanM : LayeredCircuit ((m - 1) + 1 + aM)) (hFMB : C_fanM.IsOver B)
    (hFM : CleanFanout C_fanM)
    (C_and : LayeredCircuit ((Nat.log 2 m + 1) + aAnd + 1)) (hAndB : C_and.IsOver B)
    (hAnd : CleanComputes C_and (fun y : BitString (Nat.log 2 m + 1) =>
      decide (∀ i : Fin (Nat.log 2 m + 1), y i = true))) :
    ∃ C : LayeredCircuit (m + (m * Nat.log 2 m + m * aR + (Nat.log 2 m + 1) * (m + aM) + aAnd) + 1),
      C.IsOver B ∧
      C.depth ≤ 2 * (C_fanR.depth + 2 * C_fanM.depth + 8) + C_and.depth ∧
      C.gateCount ≤ 2 * (m * C_fanR.gateCount +
        (Nat.log 2 m + 1) * (2 * C_fanM.gateCount + 5 * m + 4)) + C_and.gateCount ∧
      CleanComputes C (exactWeightFn m k) := by
  let r : ℕ := Nat.log 2 m
  let blkW : ℕ := m + (m + aM)
  have hPhi_ex : ∀ t : Fin (r + 1),
      ∃ Φ : LayeredCircuit blkW,
        Φ.IsOver B ∧ Φ.depth ≤ 2 * C_fanM.depth + 8 ∧
        Φ.gateCount ≤ 2 * C_fanM.gateCount + 5 * m + 4 ∧
        ∀ x : BitString m,
          Φ.eval (ket (joinBits (n := m) (m := m + aM) x (zeroStr (m + aM)))) =
            ((1 - Complex.exp (((Real.pi * ((weight x : ℝ) - (k : ℝ)) /
                (2 : ℝ) ^ t.1 : ℝ) : ℂ) * Complex.I)) / 2) •
              ket (joinBits (n := m) (m := m + aM) x (zeroStr (m + aM))) +
            ((1 + Complex.exp (((Real.pi * ((weight x : ℝ) - (k : ℝ)) /
                (2 : ℝ) ^ t.1 : ℝ) : ℂ) * Complex.I)) / 2) •
              ket (Function.update (joinBits (n := m) (m := m + aM) x (zeroStr (m + aM)))
                ⟨m, by omega⟩ true) := by
    intro t
    obtain ⟨CP, hCPB, hCPd, hCPg, hCPeval⟩ := hCP (Real.pi / (2 : ℝ) ^ t.1)
    obtain ⟨Φ, hΦB, hΦd, hΦg, hΦeval⟩ := exists_phiBlock h1 hm C_fanM hFMB hFM
      (Real.pi / (2 : ℝ) ^ t.1) CP hCPB hCPd hCPg hCPeval
    refine ⟨Φ, hΦB, hΦd, hΦg, fun x => ?_⟩
    have hmul : ((weight x : ℝ) - (k : ℝ)) * (Real.pi / (2 : ℝ) ^ t.1) =
        Real.pi * ((weight x : ℝ) - (k : ℝ)) / (2 : ℝ) ^ t.1 := by ring
    rw [← hmul]
    exact hΦeval x
  choose phiBlock hphiB hphi_d hphi_g hphi_eval using hPhi_ex
  let coeff0 (x : BitString m) (t : Fin (r + 1)) : ℂ :=
    (1 - Complex.exp (((Real.pi * ((weight x : ℝ) - (k : ℝ)) /
      (2 : ℝ) ^ t.1 : ℝ) : ℂ) * Complex.I)) / 2
  let coeff1 (x : BitString m) (t : Fin (r + 1)) : ℂ :=
    (1 + Complex.exp (((Real.pi * ((weight x : ℝ) - (k : ℝ)) /
      (2 : ℝ) ^ t.1 : ℝ) : ℂ) * Complex.I)) / 2
  let aTot : ℕ := m * r + m * aR + (r + 1) * (m + aM) + aAnd
  let N : ℕ := m + aTot + 1
  let copyPos := ewCopyPos m r aR aM aAnd
  let eFanX := ewFanX m r aR aM aAnd
  let ePhi := ewPhi m r aR aM aAnd
  let eAnd := ewAnd m r aR aM aAnd hm
  have heFanX_apply : ∀ (j : Fin m) (s : Fin (r + 1 + aR)), eFanX j s =
      if h0 : s.1 = 0 then ⟨j.1, by omega⟩
      else if h1' : s.1 < r + 1 then ⟨m + (s.1 - 1) * m + j.1, by
        have := ew_mul_add_lt' (by omega : s.1 - 1 < r) j.2; omega⟩
      else ⟨m + m * r + j.1 * aR + (s.1 - (r + 1)), by
        have := ew_mul_add_lt j.2 (by omega : s.1 - (r + 1) < aR); omega⟩ := fun _ _ => rfl
  have hePhi_apply : ∀ (t : Fin (r + 1)) (s : Fin blkW), ePhi t s =
      if hs : s.1 < m then copyPos t ⟨s.1, hs⟩
      else ⟨m + m * r + m * aR + t.1 * (m + aM) + (s.1 - m), by
        have := ew_mul_add_lt t.2 (by omega : s.1 - m < m + aM); omega⟩ := fun _ _ => rfl
  have hFanX_disj := ewFanX_disj (m := m) (r := r) (aR := aR) (aM := aM) (aAnd := aAnd) C_fanR
  have hPhi_disj := ewPhi_disj (m := m) (r := r) (aR := aR) (aM := aM) (aAnd := aAnd) hm phiBlock
  let FanX : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange m).map fun j => C_fanR.mapWires (eFanX j)) hFanX_disj
  let ParPhi : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange (r + 1)).map fun t => (phiBlock t).mapWires (ePhi t))
      hPhi_disj
  let P : LayeredCircuit N := FanX.comp ParPhi
  let CAnd : LayeredCircuit N := C_and.mapWires eAnd
  let C : LayeredCircuit N := (P.comp CAnd).comp P.dagger
  have hPB : P.IsOver B :=
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_parallel _ hFanX_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
        exact LayeredCircuit.isOver_mapWires _ hFRB)
      (LayeredCircuit.isOver_parallel _ hPhi_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨t, _, rfl⟩
        exact LayeredCircuit.isOver_mapWires _ (hphiB t))
  refine ⟨C,
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp hPB (LayeredCircuit.isOver_mapWires eAnd hAndB))
      (LayeredCircuit.isOver_dagger hBinv hPB), ?_, ?_, ?_⟩
  · have hFd : FanX.depth ≤ C_fanR.depth :=
      LayeredCircuit.depth_parallel_le _ hFanX_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩; rw [LayeredCircuit.depth_mapWires]
    have hPhd : ParPhi.depth ≤ 2 * C_fanM.depth + 8 :=
      LayeredCircuit.depth_parallel_le _ hPhi_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨t, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact hphi_d t
    simp only [C, P, CAnd, LayeredCircuit.depth_comp, LayeredCircuit.depth_dagger,
      LayeredCircuit.depth_mapWires]
    omega
  · have hFg : FanX.gateCount ≤ m * C_fanR.gateCount := by
      dsimp only [FanX]
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      have hmap : ((List.finRange m).map (LayeredCircuit.gateCount ∘ fun j =>
          C_fanR.mapWires (eFanX j))) = (List.finRange m).map fun _ => C_fanR.gateCount :=
        List.map_congr_left fun j _ => by simp [LayeredCircuit.gateCount_mapWires]
      rw [hmap]; simp
    have hPhg : ParPhi.gateCount ≤ (r + 1) * (2 * C_fanM.gateCount + 5 * m + 4) := by
      dsimp only [ParPhi]
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      calc ((List.finRange (r + 1)).map (LayeredCircuit.gateCount ∘ fun t =>
              (phiBlock t).mapWires (ePhi t))).sum
          ≤ ((List.finRange (r + 1)).map fun _ => 2 * C_fanM.gateCount + 5 * m + 4).sum := by
            refine List.sum_le_sum fun t _ => ?_
            simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]; exact hphi_g t
        _ = (r + 1) * (2 * C_fanM.gateCount + 5 * m + 4) := by simp
    simp only [C, P, CAnd, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_dagger,
      LayeredCircuit.gateCount_mapWires]
    dsimp only [r] at hPhg ⊢; omega
  · rw [cleanComputes_iff]
    intro x b
    let copiedStr (c : Bool) : Fin N → Bool := fun q =>
      if h1' : q.1 < m + m * r then x ⟨q.1 % m, Nat.mod_lt _ hm⟩
      else if q = Fin.last (m + aTot) then c else false
    have hFanX_act : ∀ c : Bool,
        FanX.eval (ket (Function.update (initBasis (a := aTot) x) (Fin.last (m + aTot)) c)) =
          ket (copiedStr c) := by
      intro c
      let initC := Function.update (initBasis (a := aTot) x) (Fin.last (m + aTot)) c
      dsimp only [FanX]
      rw [LayeredCircuit.eval_parallel]
      have hstep : ∀ (l : ℕ) (hl : l ≤ m),
          (LayeredCircuit.concat (((List.finRange m).take l).map fun j =>
            C_fanR.mapWires (eFanX j))).eval (ket initC) =
            ket (fun q : Fin N =>
              if q.1 < m + m * r ∧ q.1 % m < l then x ⟨q.1 % m, Nat.mod_lt _ hm⟩
              else initC q) := by
        intro l hl
        induction l with
        | zero =>
          simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_empty]
          congr 1; funext q; simp
        | succ l ihl =>
          have hlt : l < (List.finRange m).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            concat_append_eval, ihl (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty, List.getElem_finRange]
          let j₀ : Fin m := ⟨l, hl⟩
          let y0 : Fin N → Bool := fun q =>
            if q.1 < m + m * r ∧ q.1 % m < l then x ⟨q.1 % m, Nat.mod_lt _ hm⟩ else initC q
          have hcomp : y0 ∘ eFanX j₀ = joinBits (Fin.cons (x j₀) (zeroStr r)) (zeroStr aR) := by
            funext s
            rw [Function.comp_apply, heFanX_apply]
            dsimp only [j₀]
            by_cases hs0 : s.1 = 0
            · rw [dite_eq_left hs0]
              have hs' : s = Fin.castAdd aR 0 := Fin.ext (by simp [hs0])
              conv_rhs => rw [hs', joinBits_castAdd, Fin.cons_zero]
              have hnot : ¬(l < m + m * r ∧ l % m < l) := by rw [Nat.mod_eq_of_lt hl]; omega
              have hneL : (⟨l, by dsimp only [N, aTot]; omega⟩ : Fin N) ≠ Fin.last (m + aTot) := by
                intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv; omega
              dsimp only [y0]; rw [ite_eq_right hnot]
              dsimp only [initC]; rw [Function.update_of_ne hneL, initBasis_apply,
                dite_eq_left (by omega : l < m)]
            · rw [dite_eq_right hs0]
              by_cases hs1 : s.1 < r + 1
              · rw [dite_eq_left hs1]
                have hs' : s = Fin.castAdd aR ⟨s.1, hs1⟩ := Fin.ext rfl
                have hss : (⟨s.1, hs1⟩ : Fin (r + 1)) = Fin.succ ⟨s.1 - 1, by omega⟩ :=
                  Fin.ext (by simp; omega)
                conv_rhs => rw [hs', joinBits_castAdd, hss, Fin.cons_succ, zeroStr_apply]
                have hmod : (m + (s.1 - 1) * m + l) % m = l := by
                  rw [show m + (s.1 - 1) * m + l = (1 + (s.1 - 1)) * m + l by ring,
                    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
                have hnot : ¬(m + (s.1 - 1) * m + l < m + m * r ∧
                    (m + (s.1 - 1) * m + l) % m < l) := by rw [hmod]; omega
                have hneL : (⟨m + (s.1 - 1) * m + l, by
                    have := ew_mul_add_lt' (by omega : s.1 - 1 < r) hl
                    dsimp only [N, aTot]; omega⟩ : Fin N) ≠
                    Fin.last (m + aTot) := by
                  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv
                  have := ew_mul_add_lt' (by omega : s.1 - 1 < r) hl; dsimp only [aTot] at hv; omega
                have hge : ¬(m + (s.1 - 1) * m + l < m) := by omega
                simp [y0, hnot, initC, Function.update_of_ne hneL, hge]
              · rw [dite_eq_right hs1]
                have hs' : s = Fin.natAdd (r + 1) ⟨s.1 - (r + 1), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                conv_rhs => rw [hs', joinBits_natAdd, zeroStr_apply]
                have hnot1 : ¬(m + m * r + l * aR + (s.1 - (r + 1)) < m + m * r) := by omega
                have hs_lt : s.1 - (r + 1) < aR := by omega
                have hneL : (⟨m + m * r + l * aR + (s.1 - (r + 1)), by
                    have := ew_mul_add_lt hl hs_lt; dsimp only [N, aTot]; omega⟩ : Fin N) ≠
                    Fin.last (m + aTot) := by
                  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv
                  have := ew_mul_add_lt hl hs_lt; dsimp only [aTot] at hv; omega
                have hge : ¬(m + m * r + l * aR + (s.1 - (r + 1)) < m) := by omega
                simp [y0, hnot1, initC, Function.update_of_ne hneL, hge]
          have hky : ket y0 = embedState (eFanX j₀) y0
              (ket (joinBits (Fin.cons (x j₀) (zeroStr r)) (zeroStr aR))) := by
            rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl (eFanX j₀) y0)]
          change (C_fanR.mapWires (eFanX j₀)).eval (ket y0) = _
          rw [hky, LayeredCircuit.eval_mapWires_embedState,
            ← LayeredCircuit.run_eq_eval_ket, cleanFanout_iff.mp hFR (x j₀) (zeroStr r),
            embedState_ket]
          congr 1; funext q
          by_cases hmem : ∃ s : Fin (r + 1 + aR), eFanX j₀ s = q
          · obtain ⟨s, rfl⟩ := hmem
            rw [glue_apply_emb]
            by_cases hs0 : s.1 = 0
            · have hs' : s = Fin.castAdd aR 0 := Fin.ext (by simp [hs0])
              conv_lhs => rw [hs', joinBits_castAdd, Fin.cons_zero]
              have hval : (eFanX j₀ s : ℕ) = l := by
                rw [heFanX_apply, dite_eq_left hs0]
              have hcond : (eFanX j₀ s : ℕ) < m + m * r ∧ (eFanX j₀ s : ℕ) % m < l + 1 := by
                rw [hval, Nat.mod_eq_of_lt hl]; omega
              rw [ite_eq_left hcond]
              congr 1; apply Fin.ext; dsimp only [j₀]; rw [hval, Nat.mod_eq_of_lt hl]
            · by_cases hs1 : s.1 < r + 1
              · have hs' : s = Fin.castAdd aR ⟨s.1, hs1⟩ := Fin.ext rfl
                have hss : (⟨s.1, hs1⟩ : Fin (r + 1)) = Fin.succ ⟨s.1 - 1, by omega⟩ :=
                  Fin.ext (by simp; omega)
                conv_lhs =>
                  rw [hs', joinBits_castAdd, hss, Fin.cons_succ, zeroStr_apply, Bool.false_xor]
                have hval : (eFanX j₀ s : ℕ) = m + (s.1 - 1) * m + l := by
                  rw [heFanX_apply, dite_eq_right hs0, dite_eq_left hs1]
                have hmod : (eFanX j₀ s : ℕ) % m = l := by
                  rw [hval, show m + (s.1 - 1) * m + l = (1 + (s.1 - 1)) * m + l by ring,
                    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
                have hlt_mr : (eFanX j₀ s : ℕ) < m + m * r := by
                  rw [hval]; have := ew_mul_add_lt' (by omega : s.1 - 1 < r) hl; omega
                have hcond : (eFanX j₀ s : ℕ) < m + m * r ∧ (eFanX j₀ s : ℕ) % m < l + 1 := by
                  rw [hmod]; omega
                rw [ite_eq_left hcond]
                congr 1; apply Fin.ext; exact hmod.symm
              · have hs' : s = Fin.natAdd (r + 1) ⟨s.1 - (r + 1), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                conv_lhs => rw [hs', joinBits_natAdd, zeroStr_apply]
                have hval : (eFanX j₀ s : ℕ) = m + m * r + l * aR + (s.1 - (r + 1)) := by
                  rw [heFanX_apply, dite_eq_right hs0, dite_eq_right hs1]
                have hnot : ¬((eFanX j₀ s : ℕ) < m + m * r ∧ (eFanX j₀ s : ℕ) % m < l + 1) := by
                  rw [hval]; omega
                have hs_lt : s.1 - (r + 1) < aR := by omega
                have hneL : eFanX j₀ s ≠ Fin.last (m + aTot) := fun h => by
                  have hv := congrArg Fin.val h; rw [hval, Fin.val_last] at hv
                  have := ew_mul_add_lt hl hs_lt; dsimp only [aTot] at hv; omega
                have hge : ¬((eFanX j₀ s : ℕ) < m) := by rw [hval]; omega
                rw [ite_eq_right hnot]
                simp [initC, Function.update_of_ne hneL, hge]
          · rw [glue_of_not (eFanX j₀) _ _ (forall_not_of_not_exists hmem)]
            have hne_mod : q.1 < m + m * r → q.1 % m ≠ l := by
              intro hqmr hqm
              apply hmem
              by_cases hqm' : q.1 < m
              · refine ⟨0, Fin.ext ?_⟩
                rw [heFanX_apply, dite_eq_left (by simp)]
                change l = q.1
                rw [Nat.mod_eq_of_lt hqm'] at hqm; exact hqm.symm
              · let copyIdx : ℕ := q.1 / m
                have hci1 : 1 ≤ copyIdx := Nat.div_pos (by omega) hm
                have hci2 : copyIdx < r + 1 :=
                  Nat.div_lt_of_lt_mul (show q.1 < m * (r + 1) by
                    have : m * (r + 1) = m * r + m := by ring
                    omega)
                refine ⟨⟨copyIdx, by omega⟩, Fin.ext ?_⟩
                have hnz : ¬(copyIdx = 0) := by omega
                rw [heFanX_apply, dite_eq_right hnz, dite_eq_left hci2]
                dsimp only [j₀]
                have hdiv : m * copyIdx + q.1 % m = q.1 := Nat.div_add_mod q.1 m
                have hmul : m + (copyIdx - 1) * m = m * copyIdx := by
                  have h1 : copyIdx = (copyIdx - 1) + 1 := by omega
                  conv_rhs => rw [h1]
                  ring
                change m + (copyIdx - 1) * m + l = q.1
                rw [hmul]; omega
            dsimp only [y0]
            have hiff : (q.1 < m + m * r ∧ q.1 % m < l) ↔ (q.1 < m + m * r ∧ q.1 % m < l + 1) := by
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
              · rintro ⟨h1, h2⟩; have := hne_mod h1; exact ⟨h1, by omega⟩
            rw [if_congr hiff rfl rfl]
      have h := hstep m le_rfl
      rw [List.take_of_length_le (by simp)] at h
      rw [h]; congr 1; funext q
      by_cases h1' : q.1 < m + m * r
      · have hmod : q.1 % m < m := Nat.mod_lt _ hm
        simp [copiedStr, h1', hmod]
      · dsimp only [copiedStr]
        rw [ite_eq_right (by intro hc; exact h1' hc.1), dite_eq_right h1']
        by_cases hL : q = Fin.last (m + aTot)
        · subst hL; simp [initC]
        · have hge : ¬(q.1 < m) := by omega
          simp [initC, hge, hL]
    let targetState (c : Bool) (u : Fin (r + 1) → Bool) : Fin N → Bool := fun q =>
      if h : ∃ t : Fin (r + 1), q.1 = m + m * r + m * aR + t.1 * (m + aM) then
        u h.choose
      else copiedStr c q
    have hParPhi_act : ∀ c : Bool,
        ParPhi.eval (ket (copiedStr c)) =
          ∑ u : Fin (r + 1) → Bool,
            (∏ t : Fin (r + 1), if u t then coeff1 x t else coeff0 x t) •
              ket (targetState c u) := by
      intro c
      dsimp only [ParPhi]
      rw [LayeredCircuit.eval_parallel]
      have hstep : ∀ (l : ℕ) (hl : l ≤ r + 1),
          (LayeredCircuit.concat (((List.finRange (r + 1)).take l).map fun t =>
            (phiBlock t).mapWires (ePhi t))).eval (ket (copiedStr c)) =
          ∑ u : Fin (r + 1) → Bool,
            (if ∀ t : Fin (r + 1), l ≤ t.1 → u t = false then
              ∏ t : Fin (r + 1), if t.1 < l then (if u t then coeff1 x t else coeff0 x t) else 1
            else 0) • ket (targetState c u) := by
        intro l hl
        induction l with
        | zero =>
          simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_empty]
          rw [Finset.sum_eq_single (zeroStr (r + 1))]
          · simp only [zeroStr_apply, implies_true, ↓reduceIte, Nat.not_lt_zero,
              Finset.prod_const_one, one_smul]
            congr 1; funext q
            dsimp only [targetState]
            split_ifs with h
            · simp only [zeroStr_apply]
              obtain ⟨t, ht⟩ := h
              have h1' : ¬(q.1 < m + m * r) := by omega
              have hneL : q ≠ Fin.last (m + aTot) := fun hL => by
                have hv := congrArg Fin.val hL; rw [ht, Fin.val_last] at hv
                have := ew_mul_add_lt t.2 (by omega : 0 < m + aM); dsimp only [aTot] at hv; omega
              simp [copiedStr, h1', hneL]
            · rfl
          · intro u _ hu
            have hnot : ¬(∀ t : Fin (r + 1), 0 ≤ t.1 → u t = false) := by
              intro h; apply hu; funext t; rw [zeroStr_apply]; exact h t (Nat.zero_le _)
            rw [ite_eq_right hnot, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
        | succ l ihl =>
          have hlt : l < (List.finRange (r + 1)).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            concat_append_eval, ihl (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty, List.getElem_finRange, map_sum]
          let t₀ : Fin (r + 1) := ⟨l, hl⟩
          have hact_u : ∀ u : Fin (r + 1) → Bool,
              (∀ t : Fin (r + 1), l ≤ t.1 → u t = false) →
              ((phiBlock t₀).mapWires (ePhi t₀)).eval (ket (targetState c u)) =
                coeff0 x t₀ • ket (targetState c u) +
                coeff1 x t₀ • ket (targetState c (Function.update u t₀ true)) := by
            intro u hu
            have hcomp : targetState c u ∘ ePhi t₀ =
                joinBits (n := m) (m := m + aM) x (zeroStr (m + aM)) := by
              funext s
              rw [Function.comp_apply, hePhi_apply]
              dsimp only [t₀]
              by_cases hs : s.1 < m
              · rw [dite_eq_left hs]
                have hs' : s = Fin.castAdd (m + aM) ⟨s.1, hs⟩ := Fin.ext rfl
                conv_rhs => rw [hs', joinBits_castAdd]
                have hnot : ¬∃ t : Fin (r + 1),
                    (copyPos ⟨l, hl⟩ ⟨s.1, hs⟩ : ℕ) = m + m * r + m * aR + t.1 * (m + aM) := by
                  rintro ⟨t, ht⟩
                  simp only [copyPos, ewCopyPos] at ht
                  split_ifs at ht with h0
                  · dsimp only at ht; omega
                  · dsimp only at ht; have := ew_mul_add_lt' (by omega : l - 1 < r) hs; omega
                simp only [targetState, hnot, ↓reduceDIte]
                dsimp only [copyPos, ewCopyPos]
                split_ifs with h0
                · simp only [copiedStr, show s.1 < m + m * r by omega, ↓reduceDIte]
                  congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt hs
                · have hlt' : m + (l - 1) * m + s.1 < m + m * r := by
                    have := ew_mul_add_lt' (by omega : l - 1 < r) hs; omega
                  simp only [copiedStr, hlt', ↓reduceDIte]
                  congr 1; apply Fin.ext; dsimp only
                  rw [show m + (l - 1) * m + s.1 = (1 + (l - 1)) * m + s.1 by ring,
                    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]
              · rw [dite_eq_right hs]
                have hs' : s = Fin.natAdd m ⟨s.1 - m, by dsimp only [blkW] at *; omega⟩ :=
                  Fin.ext (by dsimp; omega)
                conv_rhs => rw [hs', joinBits_natAdd, zeroStr_apply]
                dsimp only [targetState]
                split_ifs with h
                · have hch : h.choose = t₀ := by
                    have hspec := h.choose_spec
                    have hpos : 0 < m + aM := by omega
                    have hs_lt : s.1 - m < m + aM := by dsimp only [blkW] at *; omega
                    have heq' : (m + aM) * l + (s.1 - m) = (m + aM) * h.choose.1 + 0 := by
                      rw [mul_comm (m + aM) l, mul_comm (m + aM) h.choose.1]; omega
                    have hq := congrArg (· / (m + aM)) heq'
                    rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
                      Nat.div_eq_of_lt hs_lt, Nat.zero_div] at hq
                    exact Fin.ext (by dsimp [t₀]; omega)
                  rw [hch]; exact hu t₀ le_rfl
                · have h1' : ¬(m + m * r + m * aR + l * (m + aM) + (s.1 - m) < m + m * r) := by
                    omega
                  have hs_lt : s.1 - m < m + aM := by dsimp only [blkW] at *; omega
                  have hneL : (⟨m + m * r + m * aR + l * (m + aM) + (s.1 - m), by
                      have := ew_mul_add_lt hl hs_lt; dsimp only [N, aTot]; omega⟩ : Fin N) ≠
                      Fin.last (m + aTot) := by
                    intro hL; have hv := congrArg Fin.val hL; simp only [Fin.val_last] at hv
                    have := ew_mul_add_lt hl hs_lt; dsimp only [aTot] at hv; omega
                  simp [copiedStr, h1', hneL]
            have hk : ket (targetState c u) =
                embedState (ePhi t₀) (targetState c u)
                  (ket (joinBits (n := m) (m := m + aM) x (zeroStr (m + aM)))) := by
              rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl (ePhi t₀) _)]
            rw [hk, LayeredCircuit.eval_mapWires_embedState, hphi_eval t₀ x, map_add, map_smul,
              map_smul, embedState_ket, embedState_ket, ← hcomp,
              glue_comp_of_agreeOff (AgreeOff.refl (ePhi t₀) _)]
            congr 3
            funext q
            by_cases hq : q = ePhi t₀ ⟨m, by omega⟩
            · subst hq
              rw [glue_apply_emb, Function.update_self]
              have hv : (ePhi t₀ ⟨m, by omega⟩ : ℕ) =
                  m + m * r + m * aR + t₀.1 * (m + aM) := by
                rw [hePhi_apply, dite_eq_right (by dsimp; omega)]; simp
              have hex : ∃ t : Fin (r + 1),
                  (ePhi t₀ ⟨m, by omega⟩ : ℕ) =
                    m + m * r + m * aR + t.1 * (m + aM) := ⟨t₀, hv⟩
              simp only [targetState, hex, ↓reduceDIte]
              have hch : hex.choose = t₀ := by
                have hspec := hv.symm.trans hex.choose_spec
                have hpos : 0 < m + aM := by omega
                exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel hspec)).symm
              rw [hch, Function.update_self]
            · by_cases hmem : ∃ s : Fin blkW, ePhi t₀ s = q
              · obtain ⟨s, rfl⟩ := hmem
                have hne : s ≠ ⟨m, by omega⟩ := fun h => hq (congrArg _ h)
                rw [glue_apply_emb, Function.update_of_ne hne, Function.comp_apply]
                dsimp only [targetState]
                split_ifs with h
                · have hch_ne : h.choose ≠ t₀ := by
                    intro heq
                    have hs := h.choose_spec
                    rw [heq] at hs
                    apply hne
                    rw [hePhi_apply] at hs
                    by_cases hsm : s.1 < m
                    · rw [dite_eq_left hsm] at hs
                      dsimp only [copyPos, ewCopyPos] at hs
                      split_ifs at hs
                      · dsimp only at hs; omega
                      · dsimp only at hs
                        have := ew_mul_add_lt' (by omega : t₀.1 - 1 < r) hsm; omega
                    · rw [dite_eq_right hsm] at hs
                      dsimp only at hs
                      exact Fin.ext (by change s.1 = m; omega)
                  rw [Function.update_of_ne hch_ne]
                · rfl
              · rw [glue_of_not (ePhi t₀) _ _ (forall_not_of_not_exists hmem)]
                dsimp only [targetState]
                split_ifs with h
                · have hch_ne : h.choose ≠ t₀ := by
                    intro heq; apply hq
                    apply Fin.ext
                    have hv : (ePhi t₀ ⟨m, by omega⟩ : ℕ) =
                        m + m * r + m * aR + t₀.1 * (m + aM) := by
                      rw [hePhi_apply, dite_eq_right (by dsimp; omega)]; simp
                    rw [hv, ← heq]; exact h.choose_spec
                  rw [Function.update_of_ne hch_ne]
                · rfl
          ext z
          simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul]
          have hterm_eq : ∀ u : Fin (r + 1) → Bool,
              ((if ∀ t : Fin (r + 1), l ≤ t.1 → u t = false then
                ∏ t : Fin (r + 1), if t.1 < l then (if u t then coeff1 x t else coeff0 x t) else 1
              else 0) • ((phiBlock t₀).mapWires (ePhi t₀)).eval (ket (targetState c u))).ofLp z =
              (if ∀ t : Fin (r + 1), l + 1 ≤ t.1 → u t = false then
                if u t₀ = false then
                  ((∏ t : Fin (r + 1),
                    if t.1 < l then (if u t then coeff1 x t else coeff0 x t) else 1) *
                    coeff0 x t₀) * (ket (targetState c u)).ofLp z +
                  ((∏ t : Fin (r + 1),
                    if t.1 < l then (if u t then coeff1 x t else coeff0 x t) else 1) *
                    coeff1 x t₀) * (ket (targetState c (Function.update u t₀ true))).ofLp z
                else 0
              else 0) := by
            intro u
            by_cases hu : ∀ t : Fin (r + 1), l ≤ t.1 → u t = false
            · have hu1 : ∀ t : Fin (r + 1), l + 1 ≤ t.1 → u t = false :=
                fun t ht => hu t (by omega)
              have hut0 : u t₀ = false := hu t₀ le_rfl
              rw [ite_eq_left hu, ite_eq_left hu1, ite_eq_left hut0, hact_u u hu]
              simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
                smul_eq_mul]
              ring
            · rw [ite_eq_right hu, zero_smul, WithLp.ofLp_zero, Pi.zero_apply]
              symm
              by_cases hu1 : ∀ t : Fin (r + 1), l + 1 ≤ t.1 → u t = false
              · have hut0 : u t₀ ≠ false := by
                  intro h0; apply hu; intro t ht
                  by_cases htl : t.1 = l
                  · have : t = t₀ := Fin.ext htl; rwa [this]
                  · exact hu1 t (by omega)
                rw [ite_eq_left hu1, ite_eq_right hut0]
              · rw [ite_eq_right hu1]
          have hL_rew :
              ∑ u : Fin (r + 1) → Bool,
                (((phiBlock t₀).mapWires (ePhi t₀)).eval
                  ((if ∀ t : Fin (r + 1), l ≤ t.1 → u t = false then
                    ∏ t : Fin (r + 1), if t.1 < l then (if u t then coeff1 x t else coeff0 x t)
                      else 1
                  else 0) • ket (targetState c u))).ofLp z =
              ∑ u : Fin (r + 1) → Bool,
                (if ∀ t : Fin (r + 1), l + 1 ≤ t.1 → u t = false then
                  if u t₀ = false then
                    ((∏ t : Fin (r + 1),
                      if t.1 < l then (if u t then coeff1 x t else coeff0 x t) else 1) *
                      coeff0 x t₀) * (ket (targetState c u)).ofLp z +
                    ((∏ t : Fin (r + 1),
                      if t.1 < l then (if u t then coeff1 x t else coeff0 x t) else 1) *
                      coeff1 x t₀) * (ket (targetState c (Function.update u t₀ true))).ofLp z
                  else 0
                else 0) :=
            Finset.sum_congr rfl fun u _ => by rw [map_smul]; exact hterm_eq u
          refine hL_rew.trans ?_
          have hsplit_rhs : ∀ v : Fin (r + 1) → Bool,
              (if ∀ t : Fin (r + 1), l + 1 ≤ t.1 → v t = false then
                ∏ t : Fin (r + 1),
                  if t.1 < l + 1 then (if v t then coeff1 x t else coeff0 x t) else 1
              else 0) * (ket (targetState c v)).ofLp z =
              (if ∀ t : Fin (r + 1), l + 1 ≤ t.1 → v t = false then
                if v t₀ = false then
                  ((∏ t : Fin (r + 1),
                    if t.1 < l then (if v t then coeff1 x t else coeff0 x t) else 1) *
                    coeff0 x t₀) * (ket (targetState c v)).ofLp z
                else
                  ((∏ t : Fin (r + 1),
                    if t.1 < l then (if v t then coeff1 x t else coeff0 x t) else 1) *
                    coeff1 x t₀) * (ket (targetState c v)).ofLp z
              else 0) := by
            intro v
            by_cases hv : ∀ t : Fin (r + 1), l + 1 ≤ t.1 → v t = false
            · rw [ite_eq_left hv, ite_eq_left hv]
              have hprod_split :
                  (∏ t : Fin (r + 1),
                    if t.1 < l + 1 then (if v t then coeff1 x t else coeff0 x t) else 1) =
                  (∏ t : Fin (r + 1),
                    if t.1 < l then (if v t then coeff1 x t else coeff0 x t) else 1) *
                    (if v t₀ then coeff1 x t₀ else coeff0 x t₀) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀)]
                have h1' : (if t₀.1 < l + 1 then (if v t₀ then coeff1 x t₀ else coeff0 x t₀)
                    else 1) = if v t₀ then coeff1 x t₀ else coeff0 x t₀ := by simp [t₀]
                rw [h1', mul_comm]
                congr 1
                rw [← Finset.mul_prod_erase Finset.univ
                  (fun t : Fin (r + 1) =>
                    if t.1 < l then (if v t then coeff1 x t else coeff0 x t) else 1)
                  (Finset.mem_univ t₀)]
                have h2' : (if t₀.1 < l then (if v t₀ then coeff1 x t₀ else coeff0 x t₀) else 1) =
                    1 := by simp [t₀]
                rw [h2', one_mul]
                refine Finset.prod_congr rfl fun t ht => ?_
                have hne : t.1 ≠ l := fun h => Finset.ne_of_mem_erase ht (Fin.ext h)
                have hiff : t.1 < l + 1 ↔ t.1 < l := by omega
                rw [if_congr hiff rfl rfl]
              rw [hprod_split]
              cases hv0 : v t₀ <;> simp
            · rw [ite_eq_right hv, ite_eq_right hv, zero_mul]
          simp_rw [hsplit_rhs]
          let S0 : Finset (Fin (r + 1) → Bool) := Finset.univ.filter fun u => u t₀ = false
          let S1 : Finset (Fin (r + 1) → Bool) := Finset.univ.filter fun u => u t₀ = true
          have hun : S0 ∪ S1 = Finset.univ := by
            ext u; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and]
            cases u t₀ <;> simp
          have hdisj : Disjoint S0 S1 := by
            rw [Finset.disjoint_left]; intro u h0 h1
            have h0' := (Finset.mem_filter.mp h0).2
            have h1' := (Finset.mem_filter.mp h1).2
            rw [h0'] at h1'; cases h1'
          rw [← hun, Finset.sum_union hdisj, Finset.sum_union hdisj]
          let prodL (u : Fin (r + 1) → Bool) : ℂ :=
            ∏ t : Fin (r + 1), if t.1 < l then (if u t then coeff1 x t else coeff0 x t) else 1
          have hL1 : ∑ u ∈ S1,
              (if ∀ t : Fin (r + 1), l + 1 ≤ t.1 → u t = false then
                if u t₀ = false then
                  (prodL u * coeff0 x t₀) * (ket (targetState c u)).ofLp z +
                  (prodL u * coeff1 x t₀) * (ket (targetState c (Function.update u t₀ true))).ofLp z
                else 0 else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => by simp [(Finset.mem_filter.mp hu).2]
          rw [hL1, add_zero]
          have hL0 : ∑ u ∈ S0,
              (if ∀ t : Fin (r + 1), l + 1 ≤ t.1 → u t = false then
                if u t₀ = false then
                  (prodL u * coeff0 x t₀) * (ket (targetState c u)).ofLp z +
                  (prodL u * coeff1 x t₀) * (ket (targetState c (Function.update u t₀ true))).ofLp z
                else 0 else 0) =
              (∑ u ∈ S0, if ∀ t : Fin (r + 1), l + 1 ≤ t.1 → u t = false then
                (prodL u * coeff0 x t₀) * (ket (targetState c u)).ofLp z else 0) +
              (∑ u ∈ S0, if ∀ t : Fin (r + 1), l + 1 ≤ t.1 → u t = false then
                (prodL u * coeff1 x t₀) *
                  (ket (targetState c (Function.update u t₀ true))).ofLp z else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u hu => ?_
            have h0 := (Finset.mem_filter.mp hu).2
            by_cases hcond : ∀ t : Fin (r + 1), l + 1 ≤ t.1 → u t = false
            · rw [ite_eq_left hcond, ite_eq_left h0, ite_eq_left hcond, ite_eq_left hcond]
            · rw [ite_eq_right hcond, ite_eq_right hcond, ite_eq_right hcond, add_zero]
          rw [hL0]
          congr 1
          · refine Finset.sum_congr rfl fun u hu => ?_
            have h0 := (Finset.mem_filter.mp hu).2
            simp only [prodL, h0, ↓reduceIte]
          · refine Finset.sum_bij (fun u _ => Function.update u t₀ true)
              (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self _ _ _⟩)
              (fun u₁ hu₁ u₂ hu₂ heq => by
                funext t
                by_cases ht : t = t₀
                · subst ht
                  exact ((Finset.mem_filter.mp hu₁).2).trans ((Finset.mem_filter.mp hu₂).2).symm
                · have := congrFun heq t
                  simpa [Function.update_of_ne ht] using this)
              (fun v hv => ⟨Function.update v t₀ false,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self _ _ _⟩, by
                funext t; by_cases ht : t = t₀
                · subst ht; simp [(Finset.mem_filter.mp hv).2]
                · simp [Function.update_of_ne ht]⟩)
              (fun u _ => ?_)
            have hiff : (∀ t : Fin (r + 1), l + 1 ≤ t.1 → u t = false) ↔
                (∀ t : Fin (r + 1), l + 1 ≤ t.1 → Function.update u t₀ true t = false) := by
              refine forall_congr' fun t => imp_congr_right fun ht => ?_
              have hne : t ≠ t₀ := fun h => by subst h; dsimp [t₀] at ht; omega
              rw [Function.update_of_ne hne]
            rw [if_congr hiff rfl rfl]
            by_cases hcond : ∀ t : Fin (r + 1), l + 1 ≤ t.1 → Function.update u t₀ true t = false
            · rw [ite_eq_left hcond, ite_eq_left hcond]
              have hprod : prodL u = ∏ t : Fin (r + 1), if t.1 < l then
                  (if Function.update u t₀ true t then coeff1 x t else coeff0 x t) else 1 := by
                refine Finset.prod_congr rfl fun t _ => ?_
                by_cases htl : t.1 < l
                · have hne : t ≠ t₀ := fun h => by subst h; dsimp [t₀] at htl; omega
                  simp [htl, Function.update_of_ne hne]
                · simp [htl]
              simp only [Function.update_self, Bool.true_eq_false, ↓reduceIte, hprod]
            · rw [ite_eq_right hcond, ite_eq_right hcond]
      have h := hstep (r + 1) le_rfl
      rw [List.take_of_length_le (by simp)] at h
      rw [h]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hvac : ∀ t : Fin (r + 1), r + 1 ≤ t.1 → u t = false := fun t ht => by omega
      rw [ite_eq_left hvac]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      simp [t.2]
    have hP_act : ∀ c : Bool,
        P.eval (ket (Function.update (initBasis (a := aTot) x) (Fin.last (m + aTot)) c)) =
          ∑ u : Fin (r + 1) → Bool,
            (∏ t : Fin (r + 1), if u t then coeff1 x t else coeff0 x t) •
              ket (targetState c u) := fun c => by
      simp only [P, LayeredCircuit.eval_comp, hFanX_act, hParPhi_act]
    have hCAnd_target : ∀ (c : Bool) (u : Fin (r + 1) → Bool),
        CAnd.eval (ket (targetState c u)) =
          ket (targetState (c ^^ decide (∀ t : Fin (r + 1), u t = true)) u) := by
      intro c u
      let inpAnd : Fin ((r + 1) + aAnd + 1) → Bool :=
        Function.update (initBasis (a := aAnd) u) (Fin.last ((r + 1) + aAnd)) c
      have hcomp : targetState c u ∘ eAnd = inpAnd := by
        funext s
        rw [Function.comp_apply, show eAnd s = ewAnd m r aR aM aAnd hm s from rfl, ewAnd_apply]
        by_cases h1' : s.1 < r + 1
        · rw [dite_eq_left h1']
          have hex : ∃ t : Fin (r + 1),
              m + m * r + m * aR + s.1 * (m + aM) = m + m * r + m * aR + t.1 * (m + aM) :=
            ⟨⟨s.1, h1'⟩, rfl⟩
          simp only [targetState, hex, ↓reduceDIte]
          have hch : hex.choose = ⟨s.1, h1'⟩ := by
            have := hex.choose_spec
            have hpos : 0 < m + aM := by omega
            exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel this)).symm
          have hneL : s ≠ Fin.last ((r + 1) + aAnd) := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [hch]; simp [inpAnd, Function.update_of_ne hneL, h1']
        · rw [dite_eq_right h1']
          by_cases h2' : s.1 < (r + 1) + aAnd
          · rw [dite_eq_left h2']
            have hnot : ¬∃ t : Fin (r + 1),
                m + m * r + m * aR + (r + 1) * (m + aM) + (s.1 - (r + 1)) =
                  m + m * r + m * aR + t.1 * (m + aM) := by
              rintro ⟨t, ht⟩
              have := ew_mul_add_lt t.2 (by omega : 0 < m + aM); omega
            have hneL : s ≠ Fin.last ((r + 1) + aAnd) := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            have hneL' : (⟨m + m * r + m * aR + (r + 1) * (m + aM) + (s.1 - (r + 1)),
                by dsimp only [N, aTot]; omega⟩ : Fin N) ≠ Fin.last (m + aTot) := fun h => by
              have := congrArg Fin.val h; simp only [Fin.val_last] at this
              dsimp only [aTot] at this; omega
            have hnotmr : ¬(m + m * r + m * aR + (r + 1) * (m + aM) + (s.1 - (r + 1)) <
                m + m * r) := by omega
            simp [targetState, hnot, copiedStr, hnotmr, hneL', inpAnd, Function.update_of_ne hneL,
              h1']
          · rw [dite_eq_right h2']
            have hsL : s = Fin.last ((r + 1) + aAnd) := Fin.ext (by simp; omega)
            have hnot : ¬∃ t : Fin (r + 1),
                (Fin.last (m + aTot) : ℕ) = m + m * r + m * aR + t.1 * (m + aM) := by
              rintro ⟨t, ht⟩; simp only [Fin.val_last] at ht
              have := ew_mul_add_lt t.2 (by omega : 0 < m + aM); dsimp only [aTot] at ht; omega
            have hnotmr : ¬((Fin.last (m + aTot) : ℕ) < m + m * r) := by
              simp only [Fin.val_last]; dsimp only [aTot]; omega
            dsimp only [targetState, copiedStr, inpAnd]
            rw [hsL, Function.update_self]
            change (if h : ∃ t : Fin (r + 1),
                (Fin.last (m + aTot) : ℕ) = m + m * r + m * aR + t.1 * (m + aM) then u h.choose
              else if (Fin.last (m + aTot) : ℕ) < m + m * r then _
              else if Fin.last (m + aTot) = Fin.last (m + aTot) then c else false) = c
            rw [dite_eq_right hnot, ite_eq_right hnotmr, ite_eq_left rfl]
      have hk : ket (targetState c u) = embedState eAnd (targetState c u) (ket inpAnd) := by
        rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl eAnd _)]
      rw [hk]
      dsimp only [CAnd]
      rw [LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
        (cleanComputes_iff _ _).mp hAnd u c, embedState_ket]
      congr 1; funext q
      have heL : eAnd (Fin.last ((r + 1) + aAnd)) = Fin.last (m + aTot) := by
        rw [show eAnd _ = ewAnd m r aR aM aAnd hm _ from rfl, ewAnd_apply,
          dite_eq_right (by simp; omega), dite_eq_right (by simp)]
      by_cases hq : q = Fin.last (m + aTot)
      · subst hq
        have hnot : ¬∃ t : Fin (r + 1),
            (Fin.last (m + aTot) : ℕ) = m + m * r + m * aR + t.1 * (m + aM) := by
          rintro ⟨t, ht⟩; simp only [Fin.val_last] at ht
          have := ew_mul_add_lt t.2 (by omega : 0 < m + aM); dsimp only [aTot] at ht; omega
        have hnotmr : ¬((Fin.last (m + aTot) : ℕ) < m + m * r) := by
          simp only [Fin.val_last]; dsimp only [aTot]; omega
        rw [← heL, glue_apply_emb, Function.update_self, heL]
        dsimp only [targetState, copiedStr]
        rw [dite_eq_right hnot, dite_eq_right hnotmr, ite_eq_left rfl]
      · by_cases hmem : ∃ s : Fin ((r + 1) + aAnd + 1), eAnd s = q
        · obtain ⟨s, rfl⟩ := hmem
          have hne : s ≠ Fin.last ((r + 1) + aAnd) := fun h => hq (by rw [h, heL])
          rw [glue_apply_emb, Function.update_of_ne hne]
          have hprev := congrFun hcomp s
          simp only [Function.comp_apply, inpAnd, Function.update_of_ne hne] at hprev
          rw [← hprev]
          dsimp only [targetState, copiedStr]
          split_ifs <;> rfl
        · rw [glue_of_not eAnd _ _ (forall_not_of_not_exists hmem)]
          dsimp only [targetState, copiedStr]
          split_ifs <;> rfl
    have hCAnd_P : CAnd.eval
        (P.eval (ket (Function.update (initBasis (a := aTot) x) (Fin.last (m + aTot)) b))) =
        P.eval (ket (Function.update (initBasis (a := aTot) x) (Fin.last (m + aTot))
          (b ^^ exactWeightFn m k x))) := by
      rw [hP_act b, hP_act (b ^^ exactWeightFn m k x), map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, hCAnd_target b u]
      by_cases hwx : weight x = k
      · have hEX : exactWeightFn m k x = true := exactWeightFn_eq_true_iff.mpr hwx
        rw [hEX]
        by_cases hu : u = oneStr (r + 1)
        · subst hu
          simp
        · have hex0 : ∃ t : Fin (r + 1), u t = false := by
            by_contra h; push Not at h; apply hu; funext t
            cases hut : u t
            · exact False.elim (h t hut)
            · exact (oneStr_apply _ _).symm
          obtain ⟨t, ht⟩ := hex0
          have hc0 : coeff0 x t = 0 := by
            dsimp only [coeff0]; rw [hwx]; simp
          have hprod0 : (∏ s : Fin (r + 1), if u s then coeff1 x s else coeff0 x s) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht, hc0])
          simp [hprod0]
      · have hEX : exactWeightFn m k x = false := by
          rw [Bool.eq_false_iff]; intro h; exact hwx (exactWeightFn_eq_true_iff.mp h)
        rw [hEX, Bool.xor_false]
        obtain ⟨tstar, htstar⟩ :=
          exp_pi_mul_sub_div_two_pow_eq_neg_one hm hk (weight_le_length x) hwx
        by_cases hu : u tstar = true
        · have hc1 : coeff1 x tstar = 0 := by
            dsimp only [coeff1]; rw [htstar]; norm_num
          have hprod0 : (∏ s : Fin (r + 1), if u s then coeff1 x s else coeff0 x s) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ tstar) (by simp [hu, hc1])
          simp [hprod0]
        · have hnotall : ¬(∀ t : Fin (r + 1), u t = true) := fun h => hu (h tstar)
          simp [hnotall]
    rw [LayeredCircuit.run_eq_eval_ket]
    dsimp only [C]
    rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_comp, hCAnd_P,
      LayeredCircuit.eval_dagger_eval]

end Papers.arxiv_2601_03243
