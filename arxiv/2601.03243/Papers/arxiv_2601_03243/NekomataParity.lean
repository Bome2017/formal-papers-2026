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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moore's Nekomata-to-Parity and Parity-to-Fanout Reductions

This module formalizes the constant-depth reductions from exact $n$-qubit nekomata preparation to
clean exact $\mathsf{Parity}_n$ computation (`parity_of_nekomata`) and from clean exact
$\mathsf{Parity}_n$ to clean exact quantum fanout $\mathsf{F}_n$ (`fanout_of_parity`), used in
`arXiv:2601.03243` (§2–§3).

## Main definitions

* `Papers.arxiv_2601_03243.CleanFanout`: clean exact computation of the fanout unitary $F_m$.

## Main results

* `Papers.arxiv_2601_03243.parity_of_nekomata`: exact clean parity from an exact nekomata.
* `Papers.arxiv_2601_03243.fanout_of_parity`: exact clean fanout from exact clean parity.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-- Clean exact computation of the fanout unitary `F_m`:
`C |b, x_1, ..., x_m, 0^a⟩ = |b, x_1 ⊕ b, ..., x_m ⊕ b, 0^a⟩` for all `b, x`. -/
def CleanFanout {m a : ℕ} (C : LayeredCircuit (m + 1 + a)) : Prop :=
  ∀ (b : Bool) (x : Fin m → Bool),
    C.run (joinBits (Fin.cons b x) (zeroStr a)) =
      ket (joinBits (Fin.cons b (fun i => x i ^^ b)) (zeroStr a))

theorem cleanFanout_iff {m a : ℕ} {C : LayeredCircuit (m + 1 + a)} :
    CleanFanout C ↔
      ∀ (b : Bool) (x : Fin m → Bool),
        C.run (joinBits (Fin.cons b x) (zeroStr a)) =
          ket (joinBits (Fin.cons b (fun i => x i ^^ b)) (zeroStr a)) :=
  Iff.rfl

/-- **Moore's Nekomata-to-Parity Reduction** (`arXiv:2601.03243`, §2–§3):
given a circuit `U` over an inverse-closed gate set `B ⊇ QACGateSet` preparing an `n`-qubit
nekomata on `n + m` qubits, there is a circuit over `B` of depth at most `4 * U.depth + 9` and
gate count at most `4 * U.gateCount + 8 * n + 2 * m + 3` that cleanly computes `Parity_n`. -/
theorem parity_of_nekomata {B : Set (Σ k, Gate k)} (hB : QACGateSet ⊆ B)
    (hBinv : LayeredCircuit.GateSetInvClosed B)
    {n m : ℕ} (U : LayeredCircuit (n + m)) (hUB : U.IsOver B)
    (hU : IsNekomata n m (U.run (zeroStr (n + m)))) :
    ∃ C : LayeredCircuit (n + (n + m) + 1),
      C.IsOver B ∧
      C.depth ≤ 4 * U.depth + 9 ∧
      C.gateCount ≤ 4 * U.gateCount + 8 * n + 2 * m + 3 ∧
      CleanComputes C (Cslib.parity n) := by
  obtain ⟨φ₀, φ₁, hφ₀, hφ₁, hnek⟩ := isNekomata_iff.mp hU
  let N : ℕ := n + (n + m) + 1
  -- Wire layout: `0..n-1` = input `x`, `n..2n+m-1` = nekomata workspace, `2n+m` = target `b`.
  let eU : Fin (n + m) ↪ Fin N :=
    ⟨fun i => ⟨n + i.1, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eOR : Fin ((n + m) + 1) ↪ Fin N :=
    ⟨fun i => ⟨n + i.1, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eCZ (i : Fin n) : Fin 2 ↪ Fin N :=
    ⟨fun j => if j = 0 then ⟨i.1, by omega⟩ else ⟨n + i.1, by omega⟩,
     fun a b h => by
      fin_cases a <;> fin_cases b
      · rfl
      · have hv := congrArg Fin.val h; change i.1 = n + i.1 at hv; omega
      · have hv := congrArg Fin.val h; change n + i.1 = i.1 at hv; omega
      · rfl⟩
  have hCZ_disj : ((List.finRange n).map fun i => (czCircuit 2).mapWires (eCZ i)).Pairwise
      (fun C₁ C₂ => ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun {i j} hij =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
        have hv := congrArg Fin.val heq
        fin_cases a <;> fin_cases b
        · change i.1 = j.1 at hv; exact hij (Fin.ext hv)
        · change i.1 = n + j.1 at hv; omega
        · change n + i.1 = j.1 at hv; omega
        · change n + i.1 = n + j.1 at hv; exact hij (Fin.ext (by omega))) _ _
  let CU : LayeredCircuit N := U.mapWires eU
  let CCZ : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange n).map fun i => (czCircuit 2).mapWires (eCZ i))
      hCZ_disj
  let COR : LayeredCircuit N := (orCircuit (n + m)).mapWires eOR
  let P : LayeredCircuit N := (CU.comp CCZ).comp CU.dagger
  let C : LayeredCircuit N := (P.comp COR).comp P.dagger
  have hCZB : CCZ.IsOver B :=
    LayeredCircuit.isOver_parallel _ hCZ_disj fun D hD => by
      rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
      exact LayeredCircuit.isOver_mapWires _ (czCircuit_isOver hB 2)
  have hPB : P.IsOver B :=
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp (LayeredCircuit.isOver_mapWires eU hUB) hCZB)
      (LayeredCircuit.isOver_dagger hBinv (LayeredCircuit.isOver_mapWires eU hUB))
  refine ⟨C,
    LayeredCircuit.isOver_comp (LayeredCircuit.isOver_comp hPB
      (LayeredCircuit.isOver_mapWires eOR (orCircuit_isOver hB (n + m))))
      (LayeredCircuit.isOver_dagger hBinv hPB), ?_, ?_, ?_⟩
  · have hCZd : CCZ.depth ≤ 3 :=
      LayeredCircuit.depth_parallel_le _ hCZ_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact czCircuit_depth_le 2
    have hPd : P.depth ≤ 2 * U.depth + 3 := by
      simp only [P, CU, LayeredCircuit.depth_comp, LayeredCircuit.depth_dagger,
        LayeredCircuit.depth_mapWires]
      omega
    simp only [C, COR, LayeredCircuit.depth_comp, LayeredCircuit.depth_dagger,
      LayeredCircuit.depth_mapWires]
    linarith [orCircuit_depth_le (n + m)]
  · have hCZg : CCZ.gateCount ≤ 3 * n := by
      rw [LayeredCircuit.gateCount_parallel]
      calc (((List.finRange n).map fun i => (czCircuit 2).mapWires (eCZ i)).map
              LayeredCircuit.gateCount).sum
          ≤ ((List.finRange n).map fun _ => 3).sum := by
            rw [List.map_map]
            refine List.sum_le_sum fun i _ => ?_
            simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]
            exact czCircuit_gateCount_le 2
        _ = 3 * n := by simp [Nat.mul_comm]
    have hPg : P.gateCount ≤ 2 * U.gateCount + 3 * n := by
      simp only [P, CU, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_dagger,
        LayeredCircuit.gateCount_mapWires]
      omega
    simp only [C, COR, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_dagger,
      LayeredCircuit.gateCount_mapWires]
    linarith [orCircuit_gateCount_le (n + m)]
  · -- Verify clean action on `|x, 0^{n+m}, b⟩`!
    rw [cleanComputes_iff]
    intro x b
    let x0 : Fin N → Bool := Function.update (initBasis (a := n + m) x) (Fin.last (n + (n + m))) b
    have hCCZ_ket : ∀ (y : Fin N → Bool),
        CCZ.eval (ket y) =
          (∏ i : Fin n, if y ⟨i.1, by omega⟩ && y ⟨n + i.1, by omega⟩ then (-1 : ℂ) else 1) •
            ket y := by
      intro y
      dsimp only [CCZ]
      rw [LayeredCircuit.eval_parallel]
      have hlist : ∀ (L : List (Fin n)),
          (LayeredCircuit.concat (L.map fun i => (czCircuit 2).mapWires (eCZ i))).eval (ket y) =
            (L.map fun i => if y ⟨i.1, by omega⟩ && y ⟨n +
              i.1, by omega⟩ then (-1 : ℂ) else 1).prod •
              ket y := by
        intro L
        induction L with
        | nil => simp
        | cons i L ih =>
          rw [List.map_cons, LayeredCircuit.concat_cons, LayeredCircuit.eval_comp]
          have hstep : ((czCircuit 2).mapWires (eCZ i)).eval (ket y) =
              (if y ⟨i.1, by omega⟩ && y ⟨n + i.1, by omega⟩ then (-1 : ℂ) else 1) • ket y := by
            have hk : ket y = embedState (eCZ i) y (ket (y ∘ eCZ i)) := by
              rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl (eCZ i) y)]
            rw [hk, LayeredCircuit.eval_mapWires_embedState, czCircuit_eval_ket (by omega : 1 ≤ 2),
              map_smul, embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl (eCZ i) y)]
            congr 1
            have hiff : (∀ j : Fin 2, (y ∘ eCZ i) j = true) ↔
                (y ⟨i.1, by omega⟩ && y ⟨n + i.1, by omega⟩) = true := by
              rw [Fin.forall_fin_two, Bool.and_eq_true]; rfl
            exact if_congr hiff rfl rfl
          rw [hstep, map_smul, ih, smul_smul, List.map_cons, List.prod_cons]
      rw [hlist (List.finRange n), Finset.prod_eq_multiset_prod]
      congr 1
    have hcomp_x0 : x0 ∘ eU = zeroStr (n + m) := by
      funext i
      have hne : eU i ≠ Fin.last (n + (n + m)) := fun h => by
        have hv := congrArg Fin.val h; change n + i.1 = n + (n + m) at hv; omega
      have hge : ¬(eU i : ℕ) < n := by change ¬(n + i.1 < n); omega
      simp [x0, Function.update_of_ne hne, hge]
    have hCU : CU.eval (ket x0) = embedState eU x0 (U.run (zeroStr (n + m))) := by
      have hk : ket x0 = embedState eU x0 (ket (zeroStr (n + m))) := by
        rw [embedState_ket, ← hcomp_x0, glue_comp_of_agreeOff (AgreeOff.refl eU x0)]
      dsimp only [CU]
      rw [hk, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.run_eq_eval_ket]
    have hpar_prod :
        (∏ i : Fin n, if x i then (-1 : ℂ) else 1) =
          if Cslib.parity n x then (-1 : ℂ) else 1 := by
      have hgen : ∀ s : Finset (Fin n),
          (∏ i ∈ s, if x i = true then (-1 : ℂ) else 1) =
            if Cslib.parityOn s x = true then (-1 : ℂ) else 1 := by
        intro s
        induction s using Finset.induction with
        | empty => simp [Cslib.parityOn_empty]
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, Cslib.parityOn_insert ha]
          cases x a <;> cases Cslib.parityOn s x <;> norm_num
      exact hgen Finset.univ
    have hCCZ_nek : CCZ.eval (CU.eval (ket x0)) =
        embedState eU x0
          (((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (zeroStr n)) φ₀ +
            ((if Cslib.parity n x then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹) •
              tensorState (ket (oneStr n)) φ₁) := by
      rw [hCU, hnek, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        map_add, map_smul, map_smul]
      congr 1
      · congr 1
        conv_lhs => rw [embedState_eq_sum]
        rw [map_sum]
        conv_rhs => rw [embedState_eq_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_smul, hCCZ_ket]
        by_cases hu : (splitBits u).1 = zeroStr n
        · have hprod1 : (∏ i : Fin n,
              if glue eU u x0 ⟨i.1, by omega⟩ && glue eU u x0 ⟨n + i.1, by omega⟩
              then (-1 : ℂ) else 1) = 1 := by
            refine Finset.prod_eq_one fun i _ => ?_
            have he : (⟨n + i.1, by omega⟩ : Fin N) = eU (Fin.castAdd m i) := Fin.ext rfl
            rw [he, glue_apply_emb]
            have h0 : u (Fin.castAdd m i) = false := by
              simpa [splitBits_fst] using congrFun hu i
            simp [h0]
          rw [hprod1, one_smul]
        · simp [tensorState_apply, ket_apply, hu]
      · rw [mul_comm, mul_smul]
        congr 1
        conv_lhs => rw [embedState_eq_sum]
        rw [map_sum]
        conv_rhs => rw [embedState_eq_sum]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_smul, hCCZ_ket, smul_smul]
        by_cases hu : (splitBits u).1 = oneStr n
        · have hprod : (∏ i : Fin n,
              if glue eU u x0 ⟨i.1, by omega⟩ && glue eU u x0 ⟨n + i.1, by omega⟩
              then (-1 : ℂ) else 1) = if Cslib.parity n x then (-1 : ℂ) else 1 := by
            rw [← hpar_prod]
            refine Finset.prod_congr rfl fun i _ => ?_
            have he : (⟨n + i.1, by omega⟩ : Fin N) = eU (Fin.castAdd m i) := Fin.ext rfl
            have hnot : ∀ j : Fin (n + m), eU j ≠ ⟨i.1, by omega⟩ := fun j hj => by
              have hv := congrArg Fin.val hj; change n + j.1 = i.1 at hv; omega
            have hneLast : (⟨i.1, by omega⟩ : Fin N) ≠ Fin.last (n + (n + m)) := fun h => by
              have hv := congrArg Fin.val h; change i.1 = n + (n + m) at hv; omega
            rw [he, glue_apply_emb, glue_of_not eU _ _ hnot]
            have h1 : u (Fin.castAdd m i) = true := by
              simpa [splitBits_fst] using congrFun hu i
            simp [x0, Function.update_of_ne hneLast, initBasis_apply, i.2, h1]
          rw [hprod, mul_comm, mul_smul]
        · simp [tensorState_apply, ket_apply, hu]
    let ψ_odd : Qubits (n + m) :=
      ((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (zeroStr n)) φ₀ +
        ((-1 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (oneStr n)) φ₁
    have hP_eval : P.eval (ket x0) =
        embedState eU x0 (if Cslib.parity n x then U.dagger.eval ψ_odd else ket (zeroStr (n +
          m))) := by
      simp only [P, LayeredCircuit.eval_comp, hCCZ_nek]
      rw [show CU.dagger = U.dagger.mapWires eU from LayeredCircuit.dagger_mapWires eU U,
        LayeredCircuit.eval_mapWires_embedState]
      cases hpar : Cslib.parity n x
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ← hnek,
          LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_dagger_eval]
      · simp only [↓reduceIte, ψ_odd]
    -- Cleanly handle `COR` action on `P.eval (ket x0)`!
    let xOut : Fin N → Bool := Function.update x0 (Fin.last (n + (n + m))) (b ^^ Cslib.parity n x)
    have hCOR_eq : COR.eval (P.eval (ket x0)) =
        embedState eU xOut
          (if Cslib.parity n x then U.dagger.eval ψ_odd else ket (zeroStr (n + m))) := by
      rw [hP_eval]
      have hOR_step : ∀ u : Fin (n + m) → Bool,
          COR.eval (ket (glue eU u x0)) =
            ket (glue eU u (Function.update x0 (Fin.last (n + (n + m)))
              (b ^^ decide (u ≠ zeroStr (n + m))))) := by
        intro u
        let y := glue eU u x0
        have hcomp : y ∘ eOR = joinBits u (fun _ : Fin 1 => b) := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · have hne : ∀ k : Fin (n + m), eU k ≠ eOR (Fin.last (n + m)) := fun k hk => by
              have hv := congrArg Fin.val hk; change n + k.1 = n + (n + m) at hv; omega
            have heq : eOR (Fin.last (n + m)) = Fin.last (n + (n + m)) :=
              Fin.ext (by change n + (n + m) = n + (n + m); rfl)
            simp only [Function.comp_apply, y]
            rw [glue_of_not eU _ _ hne, heq]
            simp only [x0, Function.update_self,
              show Fin.last (n + m) = Fin.natAdd (n + m) 0 from Fin.ext rfl, joinBits_natAdd]
          · have heq : eOR j.castSucc = eU j := Fin.ext rfl
            simp only [Function.comp_apply, y, heq, glue_apply_emb]
            rw [show j.castSucc = Fin.castAdd 1 j from rfl, joinBits_castAdd]
        have hk : ket y = embedState eOR y (ket (joinBits u (fun _ : Fin 1 => b))) := by
          rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl eOR y)]
        rw [show glue eU u x0 = y from rfl, hk]
        dsimp only [COR]
        rw [LayeredCircuit.eval_mapWires_embedState, orCircuit_eval_ket, embedState_ket]
        congr 1
        have hiff : (∃ i : Fin (n + m), joinBits u (fun _ : Fin 1 => b) i.castSucc = true) ↔
            u ≠ zeroStr (n + m) := by
          simp only [show ∀ i : Fin (n + m), i.castSucc = Fin.castAdd 1 i from fun _ => rfl,
            joinBits_castAdd, ne_eq, funext_iff, not_forall, Bool.not_eq_false, zeroStr_apply]
        funext j
        by_cases hj1 : j = Fin.last (n + (n + m))
        · subst hj1
          have heq : Fin.last (n + (n + m)) = eOR (Fin.last (n + m)) :=
            Fin.ext (by change n + (n + m) = n + (n + m); rfl)
          have hneU : ∀ k : Fin (n + m), eU k ≠ Fin.last (n + (n + m)) := fun k hk => by
            have hv := congrArg Fin.val hk; change n + k.1 = n + (n + m) at hv; omega
          rw [heq, glue_apply_emb, ← heq, glue_of_not eU _ _ hneU, Function.update_self,
            Function.update_self,
            show Fin.last (n + m) = Fin.natAdd (n + m) 0 from Fin.ext rfl, joinBits_natAdd,
            decide_eq_decide.mpr hiff]
        · by_cases hj2 : ∃ k : Fin (n + m), eU k = j
          · obtain ⟨k, rfl⟩ := hj2
            have heq : eU k = eOR k.castSucc := Fin.ext rfl
            have hne : k.castSucc ≠ Fin.last (n + m) := Fin.castSucc_ne_last k
            rw [heq, glue_apply_emb, Function.update_of_ne hne, ← heq, glue_apply_emb,
              show k.castSucc = Fin.castAdd 1 k from rfl, joinBits_castAdd]
          · have hnotOR : ∀ i : Fin (n + m + 1), eOR i ≠ j := fun i hi => by
              refine Fin.lastCases ?_ (fun k => ?_) i hi
              · intro h; apply hj1; rw [← h]
                exact Fin.ext (by change n + (n + m) = n + (n + m); rfl)
              · intro h; exact hj2 ⟨k, by rw [← h]; exact Fin.ext rfl⟩
            rw [glue_of_not eOR _ _ hnotOR, glue_of_not eU _ _ (forall_not_of_not_exists hj2),
              Function.update_of_ne hj1, show y j = x0 j from
                glue_of_not eU _ _ (forall_not_of_not_exists hj2)]
      cases hpar : Cslib.parity n x
      · simp only [Bool.false_eq_true, ↓reduceIte, embedState_ket, hOR_step]
        have hfalse : decide (zeroStr (n + m) ≠ zeroStr (n + m)) = false := by simp
        rw [hfalse, Bool.xor_false]
        congr 1
        simp only [xOut, hpar, Bool.xor_false]
      · simp only [↓reduceIte]
        have hn_pos : 0 < n := by
          by_contra h; have h0 : n = 0 := by omega
          subst h0; simp [Cslib.parity] at hpar
        conv_lhs => rw [embedState_eq_sum]
        rw [map_sum]
        conv_rhs => rw [embedState_eq_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_smul, hOR_step]
        by_cases hu : u = zeroStr (n + m)
        · subst hu
          -- `U† |ψ_odd⟩` has 0 amplitude on `zeroStr (n + m)` because `n > 0`.
          have h0u : (U.dagger.eval ψ_odd).ofLp (zeroStr (n + m)) = 0 := by
            have hinner_eq : inner ℂ (ket (zeroStr (n + m))) (U.dagger.eval ψ_odd) =
                (U.dagger.eval ψ_odd).ofLp (zeroStr (n + m)) := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
                Finset.sum_eq_single (zeroStr (n + m))]
              · simp [ket_apply]
              · intro y _ hy; simp [ket_apply, hy]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [← hinner_eq, (U.eval.inner_map_map _ _).symm, LayeredCircuit.eval_eval_dagger,
              ← LayeredCircuit.run_eq_eval_ket, hnek]
            have hn0 : inner ℂ (tensorState (ket (zeroStr n)) φ₀)
                (tensorState (ket (zeroStr n)) φ₀) = 1 := by
              rw [inner_self_eq_norm_sq_to_K, norm_tensorState, norm_ket, hφ₀]; norm_num
            have hn1 : inner ℂ (tensorState (ket (oneStr n)) φ₁)
                (tensorState (ket (oneStr n)) φ₁) = 1 := by
              rw [inner_self_eq_norm_sq_to_K, norm_tensorState, norm_ket, hφ₁]; norm_num
            have horth : inner ℂ (tensorState (ket (zeroStr n)) φ₀)
                (tensorState (ket (oneStr n)) φ₁) = 0 := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
              refine Finset.sum_eq_zero fun z _ => ?_
              simp only [tensorState_apply, ket_apply]
              by_cases hz : (splitBits z).1 = zeroStr n
              · have hne : (splitBits z).1 ≠ oneStr n := by
                  rw [hz]; intro h; have := congrFun h ⟨0, hn_pos⟩; simp at this
                simp [hne]
              · simp [hz]
            have horth' : inner ℂ (tensorState (ket (oneStr n)) φ₁)
                (tensorState (ket (zeroStr n)) φ₀) = 0 := by
              rw [← inner_conj_symm, horth, map_zero]
            simp only [ψ_odd, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              horth, horth', hn0, hn1, mul_zero, mul_one, add_zero, zero_add]
            ring
          simp [h0u]
        · simp [hu, xOut, hpar]
    -- Finally, `P.dagger` leaves the last qubit untouched and uncomputes `P` on `x` + workspace!
    have hP_xOut : P.eval (ket xOut) =
        embedState eU xOut
          (if Cslib.parity n x then U.dagger.eval ψ_odd else ket (zeroStr (n + m))) := by
      have hcomp_out : xOut ∘ eU = zeroStr (n + m) := by
        funext i
        have hne : eU i ≠ Fin.last (n + (n + m)) := fun h => by
          have hv := congrArg Fin.val h; change n + i.1 = n + (n + m) at hv; omega
        have hi := congrFun hcomp_x0 i
        simpa [xOut, Function.update_of_ne hne] using hi
      have hCU' : CU.eval (ket xOut) = embedState eU xOut (U.run (zeroStr (n + m))) := by
        have hk : ket xOut = embedState eU xOut (ket (zeroStr (n + m))) := by
          rw [embedState_ket, ← hcomp_out, glue_comp_of_agreeOff (AgreeOff.refl eU xOut)]
        dsimp only [CU]
        rw [hk, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.run_eq_eval_ket]
      have hCCZ' : CCZ.eval (CU.eval (ket xOut)) =
          embedState eU xOut
            (((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (zeroStr n)) φ₀ +
              ((if Cslib.parity n x then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹) •
                tensorState (ket (oneStr n)) φ₁) := by
        rw [hCU', hnek, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
          map_add, map_smul, map_smul]
        congr 1
        · congr 1
          conv_lhs => rw [embedState_eq_sum]
          rw [map_sum]
          conv_rhs => rw [embedState_eq_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [map_smul, hCCZ_ket]
          by_cases hu : (splitBits u).1 = zeroStr n
          · have hprod1 : (∏ i : Fin n,
                if glue eU u xOut ⟨i.1, by omega⟩ && glue eU u xOut ⟨n + i.1, by omega⟩
                then (-1 : ℂ) else 1) = 1 := by
              refine Finset.prod_eq_one fun i _ => ?_
              have he : (⟨n + i.1, by omega⟩ : Fin N) = eU (Fin.castAdd m i) := Fin.ext rfl
              rw [he, glue_apply_emb]
              have h0 : u (Fin.castAdd m i) = false := by
                simpa [splitBits_fst] using congrFun hu i
              simp [h0]
            rw [hprod1, one_smul]
          · simp [tensorState_apply, ket_apply, hu]
        · rw [mul_comm, mul_smul]
          congr 1
          conv_lhs => rw [embedState_eq_sum]
          rw [map_sum]
          conv_rhs => rw [embedState_eq_sum]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [map_smul, hCCZ_ket, smul_smul]
          by_cases hu : (splitBits u).1 = oneStr n
          · have hprod : (∏ i : Fin n,
                if glue eU u xOut ⟨i.1, by omega⟩ && glue eU u xOut ⟨n + i.1, by omega⟩
                then (-1 : ℂ) else 1) = if Cslib.parity n x then (-1 : ℂ) else 1 := by
              rw [← hpar_prod]
              refine Finset.prod_congr rfl fun i _ => ?_
              have he : (⟨n + i.1, by omega⟩ : Fin N) = eU (Fin.castAdd m i) := Fin.ext rfl
              have hnot : ∀ j : Fin (n + m), eU j ≠ ⟨i.1, by omega⟩ := fun j hj => by
                have hv := congrArg Fin.val hj; change n + j.1 = i.1 at hv; omega
              have hneLast : (⟨i.1, by omega⟩ : Fin N) ≠ Fin.last (n + (n + m)) := fun h => by
                have hv := congrArg Fin.val h; change i.1 = n + (n + m) at hv; omega
              rw [he, glue_apply_emb, glue_of_not eU _ _ hnot]
              have h1 : u (Fin.castAdd m i) = true := by
                simpa [splitBits_fst] using congrFun hu i
              simp [xOut, x0, Function.update_of_ne hneLast, initBasis_apply, i.2, h1]
            rw [hprod, mul_comm, mul_smul]
          · simp [tensorState_apply, ket_apply, hu]
      simp only [P, LayeredCircuit.eval_comp, hCCZ']
      rw [show CU.dagger = U.dagger.mapWires eU from LayeredCircuit.dagger_mapWires eU U,
        LayeredCircuit.eval_mapWires_embedState]
      cases hpar : Cslib.parity n x
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ← hnek,
          LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_dagger_eval]
      · simp only [↓reduceIte, ψ_odd]
    rw [LayeredCircuit.run_eq_eval_ket]
    change C.eval (ket x0) = _
    simp only [C, LayeredCircuit.eval_comp, hCOR_eq, ← hP_xOut, LayeredCircuit.eval_dagger_eval]
    congr 1
    funext j
    by_cases hj : j = Fin.last (n + (n + m))
    · subst hj; simp [xOut]
    · simp [xOut, x0, Function.update_of_ne hj]

/-- **Exact Fanout from Exact Parity** (`arXiv:2601.03243`, §2–§3):
conjugating a clean exact `Parity_n` circuit by `H^{⊗ (n + 1)}` on its data and target qubits
yields a clean exact `F_n` circuit with `+2` depth and `+2n + 2` gates. -/
theorem fanout_of_parity {B : Set (Σ k, Gate k)} (hB : QACGateSet ⊆ B)
    {n a : ℕ} (Cpar : LayeredCircuit (n + a + 1)) (hCB : Cpar.IsOver B)
    (hpar : CleanComputes Cpar (Cslib.parity n)) :
    ∃ Cfan : LayeredCircuit (n + 1 + a),
      Cfan.IsOver B ∧
      Cfan.depth = Cpar.depth + 2 ∧
      Cfan.gateCount = Cpar.gateCount + 2 * (n + 1) ∧
      CleanFanout Cfan := by
  -- Reindex wires of `Cpar`: map input `i ∈ Fin n` to `i + 1`, ancilla `j ∈ Fin a` to `n + 1 + j`,
  -- and target `n + a` to `0` (the control qubit of `F_n`!).
  let σ : Fin (n + a + 1) ≃ Fin (n + 1 + a) :=
    { toFun := fun i =>
        if h1 : i.1 < n then ⟨i.1 + 1, by omega⟩
        else if h2 : i.1 < n + a then ⟨i.1 + 1, by omega⟩
        else ⟨0, by omega⟩
      invFun := fun j =>
        if h0 : j.1 = 0 then ⟨n + a, by omega⟩
        else ⟨j.1 - 1, by omega⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only
        by_cases h1 : i.1 < n
        · simp [h1]
        · by_cases h2 : i.1 < n + a
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceDIte]; omega
      right_inv := fun j => by
        apply Fin.ext; dsimp only
        by_cases h0 : j.1 = 0
        · simp only [h0, ↓reduceDIte]
          have h1 : ¬(n + a < n) := by omega
          simp [h1]
        · simp only [h0, ↓reduceDIte]
          by_cases h1 : j.1 - 1 < n
          · simp only [h1, ↓reduceDIte]; omega
          · by_cases h2 : j.1 - 1 < n + a
            · simp only [h1, h2, ↓reduceDIte]; omega
            · omega }
  let e : Fin (n + a + 1) ↪ Fin (n + 1 + a) := σ.toEmbedding
  let eH : Fin (n + 1) ↪ Fin (n + 1 + a) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let HL : LayeredCircuit (n + 1 + a) := (hadamardAllLayer (n + 1)).mapWires eH
  let Cpar' : LayeredCircuit (n + 1 + a) := Cpar.mapWires e
  let Cfan : LayeredCircuit (n + 1 + a) := (HL.comp Cpar').comp HL
  refine ⟨Cfan,
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_mapWires eH (hadamardAllLayer_isOver hB (n + 1)))
        (LayeredCircuit.isOver_mapWires e hCB))
      (LayeredCircuit.isOver_mapWires eH (hadamardAllLayer_isOver hB (n + 1))), ?_, ?_, ?_⟩
  · simp [Cfan, HL, Cpar', hadamardAllLayer_depth]; ring
  · simp [Cfan, HL, Cpar', hadamardAllLayer_gateCount]; ring
  · intro b y
    let inp : Fin (n + 1 + a) → Bool := joinBits (Fin.cons b y) (zeroStr a)
    let out : Fin (n + 1 + a) → Bool := joinBits (Fin.cons b (fun i => y i ^^ b)) (zeroStr a)
    have hHL_invol : ∀ ψ : Qubits (n + 1 + a), HL.eval (HL.eval ψ) = ψ := by
      intro ψ
      have hexp : ψ = ∑ z : Fin (n + 1 + a) → Bool, ψ.ofLp z • ket z := by
        ext w; simp [WithLp.ofLp_sum, ket_apply]
      conv_lhs => rw [hexp]
      rw [map_sum, map_sum]
      conv_rhs => rw [hexp]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, map_smul]
      congr 1
      have hk : ket z = embedState eH z (ket (z ∘ eH)) := by
        rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl eH z)]
      rw [hk]
      dsimp only [HL]
      rw [LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_mapWires_embedState,
        hadamardAllLayer_involutive, embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl eH z)]
    have hHL_inp : ∀ (u : Fin (n + 1) → Bool),
        HL.eval (ket (joinBits u (zeroStr a))) =
          embedState eH (zeroStr (n + 1 + a)) ((hadamardAllLayer (n + 1)).eval (ket u)) := by
      intro u
      have hk : ket (joinBits u (zeroStr a)) = embedState eH (zeroStr (n + 1 + a)) (ket u) := by
        rw [embedState_ket]; congr 1; funext j
        by_cases hj : j.1 < n + 1
        · have heq : j = eH ⟨j.1, hj⟩ := Fin.ext rfl
          rw [heq, glue_apply_emb, show eH ⟨j.1, hj⟩ = Fin.castAdd a ⟨j.1, hj⟩ from Fin.ext rfl,
            joinBits_castAdd]
        · have hnot : ∀ i : Fin (n + 1), eH i ≠ j := fun i hi => by
            have := congrArg Fin.val hi; change i.1 = j.1 at this; omega
          rw [glue_of_not eH _ _ hnot]
          have heq : j = Fin.natAdd (n + 1) ⟨j.1 - (n + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, joinBits_natAdd]; simp
      rw [hk]
      dsimp only [HL]
      rw [LayeredCircuit.eval_mapWires_embedState]
    have hCpar'_ket : ∀ (u : Fin (n + 1) → Bool),
        Cpar'.eval (ket (joinBits u (zeroStr a))) =
          ket (joinBits (Fin.cons (u 0 ^^ Cslib.parity n (fun i => u i.succ))
            (fun i => u i.succ)) (zeroStr a)) := by
      intro u
      let x' : Fin n → Bool := fun i => u i.succ
      let c' : Bool := u 0
      let init' : Fin (n + a + 1) → Bool :=
        Function.update (initBasis (a := a) x') (Fin.last (n + a)) c'
      have hk : ket (joinBits u (zeroStr a)) =
          embedState e (zeroStr (n + 1 + a)) (ket init') := by
        rw [embedState_ket]; congr 1; funext j
        have hmem : e (σ.symm j) = j := σ.apply_symm_apply j
        rw [← hmem, glue_apply_emb, hmem]
        by_cases hj0 : j.1 = 0
        · have hj' : j = 0 := Fin.ext hj0
          subst hj'
          have hσ0 : σ.symm 0 = Fin.last (n + a) := by apply Fin.ext; simp [σ]
          rw [hσ0, show init' (Fin.last (n + a)) = c' from Function.update_self _ _ _,
            show (0 : Fin (n + 1 + a)) = Fin.castAdd a 0 from Fin.ext rfl, joinBits_castAdd]
        · by_cases hjn : j.1 < n + 1
          · have hlt : j.1 - 1 < n := by omega
            have hσj : σ.symm j = ⟨j.1 - 1, by omega⟩ := by
              apply Fin.ext
              change (if h0 : j.1 = 0 then (⟨n + a, _⟩ : Fin (n + a + 1)) else ⟨j.1 - 1, _⟩).1 =
                j.1 - 1
              simp [hj0]
            have hneL : (⟨j.1 - 1, by omega⟩ : Fin (n + a + 1)) ≠ Fin.last (n + a) := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            rw [hσj]
            simp only [init', Function.update_of_ne hneL, initBasis_apply, hlt, ↓reduceDIte, x']
            have hjcast : j = Fin.castAdd a ⟨j.1, hjn⟩ := Fin.ext rfl
            conv_lhs => rw [hjcast, joinBits_castAdd]
            congr 1; apply Fin.ext; simp; omega
          · have hσj : σ.symm j = ⟨j.1 - 1, by omega⟩ := by
              apply Fin.ext
              change (if h0 : j.1 = 0 then (⟨n + a, _⟩ : Fin (n + a + 1)) else ⟨j.1 - 1, _⟩).1 =
                j.1 - 1
              simp [hj0]
            have hneL : (⟨j.1 - 1, by omega⟩ : Fin (n + a + 1)) ≠ Fin.last (n + a) := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hge : ¬(j.1 - 1 < n) := by omega
            rw [hσj]
            simp only [init', Function.update_of_ne hneL, initBasis_apply, hge, ↓reduceDIte]
            have hjnat : j = Fin.natAdd (n + 1) ⟨j.1 - (n + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            conv_lhs => rw [hjnat, joinBits_natAdd]
            simp
      rw [hk]
      dsimp only [Cpar']
      rw [LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
        (cleanComputes_iff Cpar (Cslib.parity n)).mp hpar x' c', embedState_ket]
      congr 1; funext j
      have hmem : e (σ.symm j) = j := σ.apply_symm_apply j
      rw [← hmem, glue_apply_emb, hmem]
      by_cases hj0 : j.1 = 0
      · have hj' : j = 0 := Fin.ext hj0
        subst hj'
        have hσ0 : σ.symm 0 = Fin.last (n + a) := by apply Fin.ext; simp [σ]
        rw [hσ0, Function.update_self,
          show (0 : Fin (n + 1 + a)) = Fin.castAdd a 0 from Fin.ext rfl, joinBits_castAdd]
        rfl
      · by_cases hjn : j.1 < n + 1
        · have hlt : j.1 - 1 < n := by omega
          have hσj : σ.symm j = ⟨j.1 - 1, by omega⟩ := by
            apply Fin.ext
            change (if h0 : j.1 = 0 then (⟨n + a, _⟩ : Fin (n + a + 1)) else ⟨j.1 - 1, _⟩).1 =
              j.1 - 1
            simp [hj0]
          have hneL : (⟨j.1 - 1, by omega⟩ : Fin (n + a + 1)) ≠ Fin.last (n + a) := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          rw [hσj, Function.update_of_ne hneL]
          simp only [initBasis_apply, hlt, ↓reduceDIte, x']
          have hjcast : j = Fin.castAdd a ⟨j.1, hjn⟩ := Fin.ext rfl
          have hsucc : (⟨j.1, hjn⟩ : Fin (n + 1)) = (⟨j.1 - 1, hlt⟩ : Fin n).succ :=
            Fin.ext (by simp; omega)
          conv_rhs => rw [hjcast, joinBits_castAdd, hsucc, Fin.cons_succ]
        · have hσj : σ.symm j = ⟨j.1 - 1, by omega⟩ := by
            apply Fin.ext
            change (if h0 : j.1 = 0 then (⟨n + a, _⟩ : Fin (n + a + 1)) else ⟨j.1 - 1, _⟩).1 =
              j.1 - 1
            simp [hj0]
          have hneL : (⟨j.1 - 1, by omega⟩ : Fin (n + a + 1)) ≠ Fin.last (n + a) := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hge : ¬(j.1 - 1 < n) := by omega
          rw [hσj, Function.update_of_ne hneL]
          simp only [initBasis_apply, hge, ↓reduceDIte]
          have hjnat : j = Fin.natAdd (n + 1) ⟨j.1 - (n + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          conv_rhs => rw [hjnat, joinBits_natAdd]
          simp
    have hmid : Cpar'.eval (HL.eval (ket inp)) = HL.eval (ket out) := by
      rw [hHL_inp, hHL_inp, embedState_eq_sum, map_sum, embedState_eq_sum]
      let τ : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) :=
        (Function.Involutive.toPerm
          (fun u => Fin.cons (u 0 ^^ Cslib.parity n (fun i => u i.succ)) (fun i => u i.succ))
          (fun u => by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp
            · simp))
      rw [← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hglue : ∀ v : Fin (n + 1) → Bool,
          glue eH v (zeroStr (n + 1 + a)) = joinBits v (zeroStr a) := by
        intro v; funext j
        by_cases hj : j.1 < n + 1
        · have heq : j = eH ⟨j.1, hj⟩ := Fin.ext rfl
          rw [heq, glue_apply_emb, show eH ⟨j.1, hj⟩ = Fin.castAdd a ⟨j.1, hj⟩ from Fin.ext rfl,
            joinBits_castAdd]
        · have hnot : ∀ i : Fin (n + 1), eH i ≠ j := fun i hi => by
            have := congrArg Fin.val hi; change i.1 = j.1 at this; omega
          rw [glue_of_not eH _ _ hnot]
          have heq : j = Fin.natAdd (n + 1) ⟨j.1 - (n + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, joinBits_natAdd]; simp
      rw [map_smul, hglue, hCpar'_ket, ← hglue]
      have hττ : Fin.cons (τ u 0 ^^ Cslib.parity n (fun i => τ u i.succ))
          (fun i => τ u i.succ) = u :=
        τ.symm_apply_apply u
      rw [hττ]
      congr 1
      rw [hadamardAllLayer_eval_ket_apply, hadamardAllLayer_eval_ket_apply]
      congr 1
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hτ0 : τ u 0 = (u 0 ^^ Cslib.parity n (fun i => u i.succ)) := rfl
      have hτs : ∀ i : Fin n, τ u i.succ = u i.succ := fun _ => rfl
      rw [hτ0]
      simp_rw [hτs]
      cases b
      · simp
      · simp only [Bool.and_true, Bool.xor_true]
        have hpar : (if (u 0 ^^ Cslib.parity n fun i => u i.succ) = true then (-1 : ℂ) else 1) =
            (if u 0 = true then (-1 : ℂ) else 1) *
              (∏ i : Fin n, if u i.succ = true then (-1 : ℂ) else 1) := by
          have hp : (∏ i : Fin n, if u i.succ = true then (-1 : ℂ) else 1) =
              if Cslib.parity n (fun i => u i.succ) = true then (-1 : ℂ) else 1 := by
            have hgen : ∀ s : Finset (Fin n),
                (∏ i ∈ s, if u i.succ = true then (-1 : ℂ) else 1) =
                  if Cslib.parityOn s (fun i => u i.succ) = true then (-1 : ℂ) else 1 := by
              intro s
              induction s using Finset.induction with
              | empty => simp [Cslib.parityOn_empty]
              | @insert a s ha ih =>
                rw [Finset.prod_insert ha, ih, Cslib.parityOn_insert ha]
                cases u a.succ <;> cases Cslib.parityOn s (fun i => u i.succ) <;> norm_num
            exact hgen Finset.univ
          rw [hp]
          cases u 0 <;> cases Cslib.parity n (fun i => u i.succ) <;> norm_num
        rw [hpar, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        cases u i.succ <;> cases y i <;> norm_num
    rw [LayeredCircuit.run_eq_eval_ket]
    change Cfan.eval (ket inp) = ket out
    simp only [Cfan, LayeredCircuit.eval_comp, hmid, hHL_invol]

/-! ### Self-Contained Exact `O(2^n)`-Size `QAC` Nekomata (`cor:exact_qac0`) -/


end Papers.arxiv_2601_03243
