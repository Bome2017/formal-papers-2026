module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34273.MultigraphOrthogonal

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B (Part 2): Weighted Asymptotic Subrank and the Minimum Cut

This module formalizes the second half of Appendix B (`app:subrank`, Lemma B.4
`lem:multigraph-mincut` and Theorem B.5 `thm:mincut-subrank`) of Huanyi Zhou, *Asymptotic Rank of
Weighted Graph Tensors via Completely Positive Bounds* (`arXiv:2610.34273`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib Matrix

/-! ### Explicit Incident-Label Array & Lemma B.4 (`lem:multigraph-mincut`) -/

private abbrev IncEdgeS {k m : ℕ} (H : LooplessMultigraph k m) (s : Finset (Fin m)) (v : Fin k) :=
  {e : Fin m // e ∈ s ∧ H.Incident e v}

private noncomputable def localCoordSEquiv {k m : ℕ} (H : LooplessMultigraph k m)
    (s : Finset (Fin m)) (q : ℕ) (v : Fin k) :
    (IncEdgeS H s v → Fin q) ≃ Fin (Fintype.card (IncEdgeS H s v → Fin q)) :=
  Fintype.equivFin _

private noncomputable def multigraphSubArray (F : Type*) [Field F] {k m : ℕ}
    (H : LooplessMultigraph k m) (s : Finset (Fin m)) (q : ℕ) (hq : 0 < q) :
    TensorArray k F where
  dims v := Fintype.card (IncEdgeS H s v → Fin q)
  dims_pos v := by
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    exact Fintype.card_pos
  entry idx :=
    if ∀ (e : Fin m) (he : e ∈ s),
        (localCoordSEquiv H s q (H.src e)).symm (idx (H.src e)) ⟨e, he, .inl rfl⟩ =
        (localCoordSEquiv H s q (H.dst e)).symm (idx (H.dst e)) ⟨e, he, .inr rfl⟩
    then 1 else 0

private theorem multigraphSubArray_entry (F : Type*) [Field F] {k m : ℕ}
    (H : LooplessMultigraph k m) (s : Finset (Fin m)) (q : ℕ) (hq : 0 < q)
    (idx : ∀ v : Fin k, Fin ((multigraphSubArray F H s q hq).dims v)) :
    (multigraphSubArray F H s q hq).entry idx =
      if ∀ (e : Fin m) (he : e ∈ s),
          (localCoordSEquiv H s q (H.src e)).symm (idx (H.src e)) ⟨e, he, .inl rfl⟩ =
          (localCoordSEquiv H s q (H.dst e)).symm (idx (H.dst e)) ⟨e, he, .inr rfl⟩
      then 1 else 0 := rfl

private theorem kroneckerMul_entry_eq {k : ℕ} {R : Type*} [CommSemiring R]
    (A B : TensorArray k R) (u : ∀ d, Fin ((A.kroneckerMul B).dims d)) :
    (A.kroneckerMul B).entry u =
      A.entry (fun d ↦ (finProdFinEquiv.symm (u d)).1) *
        B.entry (fun d ↦ (finProdFinEquiv.symm (u d)).2) := rfl

private theorem ofArray_multigraphSubArray (F : Type*) [Field F] {k m : ℕ}
    (H : LooplessMultigraph k m) (s : Finset (Fin m)) {q : ℕ} (hq : 0 < q) :
    ofArray (multigraphSubArray F H s q hq) =
      ∏ e ∈ s, edgeTensor F k (H.src e) (H.dst e) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have h1 : (1 : TensorSemiring k F) = ofArray (PaperLib.TensorArray.diagArray k 1 Nat.one_pos) :=
      PaperLib.TensorSemiring.diagTensor_pos Nat.one_pos
    rw [h1]
    symm
    refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ?_
    have hd1 : ∀ v : Fin k, (multigraphSubArray F H ∅ q hq).dims v =
        (PaperLib.TensorArray.diagArray (R := F) k 1 Nat.one_pos).dims v := fun v ↦ by
      dsimp [multigraphSubArray]
      rw [Fintype.card_pi]
      exact Finset.prod_eq_one fun x _ ↦ False.elim (Finset.notMem_empty x.1 x.2.1)
    refine ⟨fun v ↦ finCongr (hd1 v), fun idx ↦ ?_⟩
    rw [multigraphSubArray_entry]
    exact (ifPos (fun _ he ↦ False.elim (Finset.notMem_empty _ he))).trans
      (PaperLib.TensorArray.diagArray_one_entry k _).symm
  | insert e₀ s he₀ ih =>
    rw [Finset.prod_insert he₀, ← ih, edgeTensor_pos F k _ _ hq,
      ← PaperLib.TensorSemiring.ofArray_kroneckerMul]
    symm
    refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ?_
    let splitEquiv (v : Fin k) :
        (IncEdgeS H (insert e₀ s) v → Fin q) ≃
          Fin ((subsetGhzArray (F := F) k {H.src e₀, H.dst e₀} q hq).dims v) ×
            (IncEdgeS H s v → Fin q) :=
      if hv : H.Incident e₀ v then
        have hv_mem : v ∈ ({H.src e₀, H.dst e₀} : Finset (Fin k)) := by
          rcases hv with rfl | rfl <;> simp
        { toFun := fun f ↦
            (Fin.cast (by simp [hv_mem])
               (f ⟨e₀, Finset.mem_insert_self e₀ s, hv⟩),
             fun e ↦ f ⟨e.1, Finset.mem_insert_of_mem e.2.1, e.2.2⟩)
          invFun := fun p e ↦
            if he : e.1 = e₀ then
              Fin.cast (by simp [hv_mem]) p.1
            else
              p.2 ⟨e.1, (Finset.mem_insert.mp e.2.1).resolve_left he, e.2.2⟩
          left_inv := fun f ↦ funext fun ⟨e, _, _⟩ ↦ by
            by_cases he : e = e₀
            · subst he; simp only [↓reduceDIte]; exact Fin.ext rfl
            · simp [he]
          right_inv := fun ⟨_, _⟩ ↦
            Prod.ext (by dsimp only; rw [difPos rfl]; exact Fin.ext rfl)
              (funext fun ⟨e, hes, _⟩ ↦ by
            have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ hes)
            simp [hne]) }
      else
        have hv_not : v ∉ ({H.src e₀, H.dst e₀} : Finset (Fin k)) := by
          intro hm; apply hv; rcases Finset.mem_insert.mp hm with rfl | h2
          · exact .inl rfl
          · exact .inr (Finset.mem_singleton.mp h2)
        { toFun := fun f ↦
            (⟨0, by simp [hv_not]⟩,
             fun e ↦ f ⟨e.1, Finset.mem_insert_of_mem e.2.1, e.2.2⟩)
          invFun := fun p e ↦
            have hne : e.1 ≠ e₀ := fun h ↦ hv (h ▸ e.2.2)
            p.2 ⟨e.1, (Finset.mem_insert.mp e.2.1).resolve_left hne, e.2.2⟩
          left_inv := fun _ ↦ funext fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨a, _⟩ ↦ Prod.ext
            (Fin.ext (by have := a.2; simp [hv_not] at this; dsimp; omega))
            rfl }
    let σ (v : Fin k) :
        Fin ((multigraphSubArray F H (insert e₀ s) q hq).dims v) ≃
          Fin (((subsetGhzArray (F := F) k {H.src e₀, H.dst e₀} q hq).kroneckerMul
            (multigraphSubArray F H s q hq)).dims v) :=
      (localCoordSEquiv H (insert e₀ s) q v).symm.trans <|
        (splitEquiv v).trans <|
          (Equiv.prodCongrRight fun _ ↦ localCoordSEquiv H s q v).trans finProdFinEquiv
    refine ⟨σ, fun idx ↦ ?_⟩
    have hsrc_mem : H.src e₀ ∈ ({H.src e₀, H.dst e₀} : Finset (Fin k)) :=
      Finset.mem_insert_self _ _
    have hdst_mem : H.dst e₀ ∈ ({H.src e₀, H.dst e₀} : Finset (Fin k)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hf1 : ∀ v : Fin k, (finProdFinEquiv.symm (σ v (idx v))).1 =
        (splitEquiv v ((localCoordSEquiv H (insert e₀ s) q v).symm (idx v))).1 := fun v ↦
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
    have hf2 : ∀ v : Fin k,
        (localCoordSEquiv H s q v).symm (finProdFinEquiv.symm (σ v (idx v))).2 =
          (splitEquiv v ((localCoordSEquiv H (insert e₀ s) q v).symm (idx v))).2 := fun v ↦ by
      have hp : finProdFinEquiv.symm (σ v (idx v)) =
          (Equiv.prodCongrRight fun _ ↦ localCoordSEquiv H s q v)
            (splitEquiv v ((localCoordSEquiv H (insert e₀ s) q v).symm (idx v))) :=
        finProdFinEquiv.symm_apply_apply _
      rw [congrArg Prod.snd hp]
      exact (localCoordSEquiv H s q v).symm_apply_apply _
    have hf2_app : ∀ (v : Fin k) (e : IncEdgeS H s v),
        (localCoordSEquiv H s q v).symm (finProdFinEquiv.symm (σ v (idx v))).2 e =
          (localCoordSEquiv H (insert e₀ s) q v).symm (idx v)
            ⟨e.1, Finset.mem_insert_of_mem e.2.1, e.2.2⟩ := by
      intro v e
      rw [hf2 v]
      dsimp only [splitEquiv]
      by_cases hv : H.Incident e₀ v
      · rw [difPos hv]; rfl
      · rw [difNeg hv]; rfl
    have he0_src : ((finProdFinEquiv.symm (σ (H.src e₀) (idx (H.src e₀)))).1).1 =
        ((localCoordSEquiv H (insert e₀ s) q (H.src e₀)).symm (idx (H.src e₀))
          ⟨e₀, Finset.mem_insert_self e₀ s, .inl rfl⟩).1 := by
      rw [hf1]; dsimp only [splitEquiv]; rw [difPos (.inl rfl)]; rfl
    have he0_dst : ((finProdFinEquiv.symm (σ (H.dst e₀) (idx (H.dst e₀)))).1).1 =
        ((localCoordSEquiv H (insert e₀ s) q (H.dst e₀)).symm (idx (H.dst e₀))
          ⟨e₀, Finset.mem_insert_self e₀ s, .inr rfl⟩).1 := by
      rw [hf1]; dsimp only [splitEquiv]; rw [difPos (.inr rfl)]; rfl
    rw [multigraphSubArray_entry, kroneckerMul_entry_eq,
      subsetGhzArray_entry_eq_ite hsrc_mem hq, multigraphSubArray_entry]
    simp_rw [hf2_app]
    set P0 := (localCoordSEquiv H (insert e₀ s) q (H.src e₀)).symm (idx (H.src e₀))
        ⟨e₀, Finset.mem_insert_self e₀ s, .inl rfl⟩ =
      (localCoordSEquiv H (insert e₀ s) q (H.dst e₀)).symm (idx (H.dst e₀))
        ⟨e₀, Finset.mem_insert_self e₀ s, .inr rfl⟩
    set Ps := ∀ (e : Fin m) (he : e ∈ s),
      (localCoordSEquiv H (insert e₀ s) q (H.src e)).symm (idx (H.src e))
        ⟨e, Finset.mem_insert_of_mem he, .inl rfl⟩ =
      (localCoordSEquiv H (insert e₀ s) q (H.dst e)).symm (idx (H.dst e))
        ⟨e, Finset.mem_insert_of_mem he, .inr rfl⟩
    have hP0_iff : (∀ d ∈ ({H.src e₀, H.dst e₀} : Finset (Fin k)),
        ((finProdFinEquiv.symm (σ d (idx d))).1).1 =
          ((finProdFinEquiv.symm (σ (H.src e₀) (idx (H.src e₀)))).1).1) ↔ P0 := by
      constructor
      · intro hall
        have hd := hall (H.dst e₀) hdst_mem
        rw [he0_dst, he0_src] at hd
        exact Fin.ext hd.symm
      · intro hp0 d hd
        rcases Finset.mem_insert.mp hd with rfl | hdd
        · rfl
        · rw [Finset.mem_singleton.mp hdd, he0_dst, he0_src]
          exact congrArg Fin.val hp0.symm
    have hPins_iff : (∀ (e : Fin m) (he : e ∈ insert e₀ s),
        (localCoordSEquiv H (insert e₀ s) q (H.src e)).symm (idx (H.src e)) ⟨e, he, .inl rfl⟩ =
        (localCoordSEquiv H (insert e₀ s) q (H.dst e)).symm (idx (H.dst e)) ⟨e, he, .inr rfl⟩) ↔
        (P0 ∧ Ps) := by
      constructor
      · intro hall
        exact ⟨hall e₀ (Finset.mem_insert_self e₀ s),
          fun e he ↦ hall e (Finset.mem_insert_of_mem he)⟩
      · rintro ⟨hp0, hps⟩ e he
        rcases Finset.mem_insert.mp he with rfl | hes
        · exact hp0
        · exact hps e hes
    by_cases hp0 : P0 <;> by_cases hps : Ps
    · rw [ifPos (hPins_iff.mpr ⟨hp0, hps⟩), ifPos (hP0_iff.mpr hp0), ifPos hps, one_mul]
    · rw [ifNeg (fun h ↦ hps (hPins_iff.mp h).2), ifNeg hps, mul_zero]
    · rw [ifNeg (fun h ↦ hp0 (hPins_iff.mp h).1), ifNeg (mt hP0_iff.mp hp0), zero_mul]
    · rw [ifNeg (fun h ↦ hp0 (hPins_iff.mp h).1), ifNeg (mt hP0_iff.mp hp0), zero_mul]

private theorem choose_le_add_one_pow' : ∀ (m r : ℕ), m.choose r ≤ (m + 1) ^ r
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | m + 1, r + 1 => by
    rw [Nat.choose_succ_succ]
    calc m.choose r + m.choose (r + 1)
        ≤ (m + 1) ^ r + (m + 1) ^ (r + 1) :=
          Nat.add_le_add (choose_le_add_one_pow' m r) (choose_le_add_one_pow' m (r + 1))
      _ = (m + 1) ^ r * (m + 2) := by rw [pow_succ]; ring
      _ ≤ (m + 2) ^ r * (m + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r)
      _ = (m + 2) ^ (r + 1) := (pow_succ _ _).symm

/-- **Lemma B.4 (`lem:multigraph-mincut`)**: binary multigraph minimum-cut formula
`log_2 aQ_F(GT_2(H)) = MinCut(H)` for every finite loopless multigraph `H` on `k ≥ 2` vertices. -/
theorem lem_multigraph_mincut (F : Type*) [Field F] {k m : ℕ} [Fact (2 ≤ k)]
    (H : LooplessMultigraph k m) :
    have : NeZero k := ⟨by have : 2 ≤ k := Fact.out; omega⟩
    Real.logb 2 (asymptoticSubrank (multigraphTensor F H 2)) = (multigraphMinCut H : ℝ) := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  set ℓ := multigraphMinCut H
  have haQ_pos : 1 ≤ asymptoticSubrank (multigraphTensor F H 2) :=
    PaperLib.TensorSemiring.asymptoticSubrank_pos_of_ne_zero
      (multigraphTensor_ne_zero F H (by decide))
  have hupper : Real.logb 2 (asymptoticSubrank (multigraphTensor F H 2)) ≤ (ℓ : ℝ) := by
    obtain ⟨S_min, hS_mem, hS_eq⟩ :=
      Finset.exists_mem_eq_inf' properCuts_nonempty (multigraphCutSize H)
    obtain ⟨hS_ne, hS_ne_univ⟩ := (Finset.mem_filter.mp hS_mem).2
    have hS_set_ne : (S_min : Set (Fin k)).Nonempty := by simpa using hS_ne
    have hSc_set_ne : (S_min : Set (Fin k))ᶜ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      exact hS_ne_univ (Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_univ x,
        fun _ ↦ by have : x ∈ (S_min : Set (Fin k)) := hemp ▸ trivial; exact this⟩)
    have hseq : ∀ N : ℕ, 1 ≤ N →
        (tensorSubrank ((multigraphTensor F H 2) ^ N) : ℝ) ^ (N : ℝ)⁻¹ ≤ (2 : ℝ) ^ ℓ := by
      intro N hN
      have hsub_le : tensorSubrank ((multigraphTensor F H 2) ^ N) ≤
          flatteningRank (S_min : Set (Fin k)) ((multigraphTensor F H 2) ^ N) :=
        PaperLib.TensorSemiring.tensorSubrank_le_flatteningRank
          hS_set_ne hSc_set_ne ((multigraphTensor F H 2) ^ N)
      have hfr_eq : flatteningRank (S_min : Set (Fin k)) ((multigraphTensor F H 2) ^ N) =
          2 ^ (ℓ * N) := by
        rw [multigraphTensor_pow F H (by decide) N,
          flatteningRank_multigraphTensor F H (Nat.one_le_pow N 2 (by decide)) S_min,
          ← pow_mul, mul_comm N, hS_eq.symm]
        rfl
      rw [hfr_eq] at hsub_le
      have hcast : (tensorSubrank ((multigraphTensor F H 2) ^ N) : ℝ) ≤
          ((2 : ℝ) ^ ℓ) ^ N := by
        rw [← pow_mul]; exact_mod_cast hsub_le
      calc (tensorSubrank ((multigraphTensor F H 2) ^ N) : ℝ) ^ (N : ℝ)⁻¹
          ≤ (((2 : ℝ) ^ ℓ) ^ N) ^ (N : ℝ)⁻¹ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (by positivity)
        _ = (2 : ℝ) ^ ℓ := Real.pow_rpow_inv_natCast (by positivity) (by omega)
    have haQ_le : asymptoticSubrank (multigraphTensor F H 2) ≤ (2 : ℝ) ^ ℓ :=
      le_of_tendsto (PaperLib.TensorSemiring.tendsto_asymptoticSubrank _)
        ((Filter.eventually_ge_atTop 1).mono hseq)
    have hlog := Real.log_le_log (by linarith) haQ_le
    rw [Real.log_pow] at hlog
    dsimp [Real.logb]
    rwa [div_le_iff₀ (Real.log_pos one_lt_two)]
  refine le_antisymm hupper ?_
  by_cases hconn : H.Connected
  · by_cases hk3 : 3 ≤ k
    · obtain ⟨hd1, c, hc⟩ := lem_integral_orthogonal hk3 H hconn
      let d := m - multigraphMinCut H
      set B_bound : ℕ := max 1 (Finset.univ.sup fun j : Fin d ↦ ∑ e : Fin m, (c e j).natAbs)
      set C_const : ℕ := (2 * B_bound + 1) ^ d
      have hC_pos : 1 ≤ C_const := Nat.one_le_pow d _ (by omega)
      have hs_bound : ∀ s : ℕ, 1 ≤ s →
          (2 : ℝ) ^ ℓ * ((C_const : ℝ)⁻¹) ^ ((s : ℝ)⁻¹) ≤
            asymptoticSubrank (multigraphTensor F H 2) := by
        intro s hs1
        set q : ℕ := 2 ^ s
        have hq2 : 2 ≤ q := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ s := Nat.pow_le_pow_right zero_lt_two hs1
        have hq_pos : 0 < q := by omega
        let Φ (lam : Fin m → Fin q) : Fin d → ℤ :=
          fun j ↦ ∑ e : Fin m, ((lam e).1 : ℤ) * c e j
        let I_box : Finset ℤ := Finset.Icc (-((B_bound * q : ℕ) : ℤ)) ((B_bound * q : ℕ) : ℤ)
        let Box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ I_box
        have hBox_ne : Box.Nonempty := by
          refine ⟨fun _ ↦ 0, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ?_⟩
          have hnn : (0 : ℤ) ≤ ((B_bound * q : ℕ) : ℤ) := by positivity
          exact ⟨by linarith, hnn⟩
        have hΦ_mem : ∀ lam : Fin m → Fin q, Φ lam ∈ Box := fun lam ↦ by
          refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_
          have hsum_abs : |Φ lam j| ≤ ((B_bound * q : ℕ) : ℤ) := by
            calc |∑ e : Fin m, ((lam e).1 : ℤ) * c e j|
                ≤ ∑ e : Fin m, |((lam e).1 : ℤ) * c e j| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ e : Fin m, ((lam e).1 : ℤ) * ((c e j).natAbs : ℤ) :=
                  Finset.sum_congr rfl fun e _ ↦ by
                    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Int.abs_eq_natAbs]
              _ ≤ ∑ e : Fin m, (q : ℤ) * ((c e j).natAbs : ℤ) :=
                  Finset.sum_le_sum fun e _ ↦
                    mul_le_mul_of_nonneg_right (by exact_mod_cast (lam e).2.le) (Nat.cast_nonneg _)
              _ = (q : ℤ) * ((∑ e : Fin m, (c e j).natAbs : ℕ) : ℤ) := by
                  rw [← Finset.mul_sum, Nat.cast_sum]
              _ ≤ (q : ℤ) * (B_bound : ℤ) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
                  have hsup : (∑ e : Fin m, (c e j).natAbs) ≤ B_bound :=
                    (Finset.le_sup (f := fun j' : Fin d ↦ ∑ e : Fin m, (c e j').natAbs)
                      (Finset.mem_univ j)).trans (le_max_right _ _)
                  exact_mod_cast hsup
              _ = ((B_bound * q : ℕ) : ℤ) := by push_cast; ring
          exact abs_le.mp hsum_abs
        have hBox_card : Box.card ≤ C_const * q ^ d := by
          have hI : I_box.card = 2 * (B_bound * q) + 1 := by
            dsimp [I_box]
            rw [Int.card_Icc]
            have : (0 : ℤ) ≤ 2 * ((B_bound * q : ℕ) : ℤ) + 1 := by positivity
            omega
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, hI, ← mul_pow]
          exact Nat.pow_le_pow_left (by nlinarith) d
        obtain ⟨g, _, hg_max⟩ := Finset.exists_mem_eq_sup' hBox_ne
          (fun g' ↦ (Finset.univ.filter fun lam : Fin m → Fin q ↦ Φ lam = g').card)
        let F_g : Finset (Fin m → Fin q) := Finset.univ.filter fun lam ↦ Φ lam = g
        set R : ℕ := F_g.card
        have hqm_le : q ^ m ≤ C_const * q ^ d * R := by
          have hpart := Finset.card_eq_sum_card_fiberwise
            (f := Φ) (s := Finset.univ) (t := Box) (fun lam _ ↦ hΦ_mem lam)
          rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_fin,
            Fintype.card_fin] at hpart
          calc q ^ m = ∑ g' ∈ Box, (Finset.univ.filter fun lam ↦ Φ lam = g').card := hpart
            _ ≤ ∑ _ ∈ Box, R := Finset.sum_le_sum fun g' hg' ↦
                (Finset.le_sup'
                  (fun g'' ↦ (Finset.univ.filter fun lam : Fin m → Fin q ↦ Φ lam = g'').card)
                  hg').trans_eq hg_max
            _ = Box.card * R := by simp
            _ ≤ C_const * q ^ d * R := Nat.mul_le_mul_right R hBox_card
        have hR_pos : 1 ≤ R := by
          by_contra hR0
          have h0 : R = 0 := by omega
          rw [h0, mul_zero] at hqm_le
          have : 1 ≤ q ^ m := Nat.one_le_pow m q hq_pos
          omega
        set T_arr := multigraphSubArray F H Finset.univ q hq_pos
        have hT_eq : ofArray T_arr = multigraphTensor F H q :=
          ofArray_multigraphSubArray F H Finset.univ hq_pos
        let v_zero : Fin k := ⟨0, NeZero.pos k⟩
        let locAt (v : Fin k) (j : Fin (T_arr.dims v)) : IncEdgeS H Finset.univ v → Fin q :=
          (localCoordSEquiv H Finset.univ q v).symm j
        let w_wt (v : Fin k) (j : Fin (T_arr.dims v)) : ℤ :=
          (if v = v_zero then dotProduct g g else 0) +
          (∑ e : IncEdgeS H Finset.univ v,
            if H.src e.1 = v then
              dotProduct (c e.1) (c e.1) * ((locAt v j e).1 : ℤ) ^ 2 -
                2 * dotProduct g (c e.1) * ((locAt v j e).1 : ℤ)
            else 0) +
          (∑ p : IncEdgeS H Finset.univ v × IncEdgeS H Finset.univ v,
            if p.1.1 < p.2.1 ∧
                (∀ u : Fin k, H.Incident p.1.1 u → H.Incident p.2.1 u → v ≤ u) then
              2 * dotProduct (c p.1.1) (c p.2.1) * ((locAt v j p.1).1 : ℤ) * ((locAt v j p.2).1 : ℤ)
            else 0)
        have hw_sum_eq : ∀ idx : (∀ v : Fin k, Fin (T_arr.dims v)),
            (∀ (e : Fin m) (he : e ∈ (Finset.univ : Finset (Fin m))),
              locAt (H.src e) (idx (H.src e)) ⟨e, he, .inl rfl⟩ =
              locAt (H.dst e) (idx (H.dst e)) ⟨e, he, .inr rfl⟩) →
            let lam : Fin m → Fin q := fun e ↦
              locAt (H.src e) (idx (H.src e)) ⟨e, Finset.mem_univ e, .inl rfl⟩
            ∑ v : Fin k, w_wt v (idx v) = dotProduct (Φ lam - g) (Φ lam - g) := by
          intro idx hcons lam
          have hloc_lam : ∀ (v : Fin k) (e : IncEdgeS H Finset.univ v),
              locAt v (idx v) e = lam e.1 := by
            rintro v ⟨e, he, rfl | rfl⟩
            · rfl
            · exact (hcons e he).symm
          dsimp only [w_wt]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hpart1 : (∑ v : Fin k, if v = v_zero then dotProduct g g else 0) = dotProduct g g :=
            by simp
          have hpart2 : (∑ v : Fin k, ∑ e : IncEdgeS H Finset.univ v,
              if H.src e.1 = v then
                dotProduct (c e.1) (c e.1) * ((locAt v (idx v) e).1 : ℤ) ^ 2 -
                  2 * dotProduct g (c e.1) * ((locAt v (idx v) e).1 : ℤ)
              else 0) =
              ∑ e : Fin m, (dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2 -
                2 * dotProduct g (c e) * ((lam e).1 : ℤ)) := by
            have hrewrite_v : ∀ v : Fin k,
                (∑ e : IncEdgeS H Finset.univ v,
                  if H.src e.1 = v then
                    dotProduct (c e.1) (c e.1) * ((locAt v (idx v) e).1 : ℤ) ^ 2 -
                      2 * dotProduct g (c e.1) * ((locAt v (idx v) e).1 : ℤ)
                  else 0) =
                ∑ e : Fin m, if H.src e = v then
                  dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2 -
                    2 * dotProduct g (c e) * ((lam e).1 : ℤ)
                else 0 := fun v ↦ by
              simp_rw [hloc_lam v]
              let emb : IncEdgeS H Finset.univ v ↪ Fin m := Function.Embedding.subtype _
              have hmap : (∑ e : IncEdgeS H Finset.univ v,
                  if H.src e.1 = v then
                    dotProduct (c e.1) (c e.1) * ((lam e.1).1 : ℤ) ^ 2 -
                      2 * dotProduct g (c e.1) * ((lam e.1).1 : ℤ)
                  else 0) =
                  ∑ e ∈ (Finset.univ : Finset (IncEdgeS H Finset.univ v)).map emb,
                    if H.src e = v then
                      dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2 -
                        2 * dotProduct g (c e) * ((lam e).1 : ℤ)
                    else 0 :=
                (Finset.sum_map Finset.univ emb fun e ↦
                  if H.src e = v then
                    dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2 -
                      2 * dotProduct g (c e) * ((lam e).1 : ℤ)
                  else 0).symm
              rw [hmap]
              refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot ↦ ?_
              have hnsrc : H.src e ≠ v := fun h ↦ hnot (Finset.mem_map.mpr
                ⟨⟨e, Finset.mem_univ e, .inl h.symm⟩, Finset.mem_univ _, rfl⟩)
              simp [hnsrc]
            simp_rw [hrewrite_v]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e _ ↦ by simp
          have hpart3 : (∑ v : Fin k, ∑ p : IncEdgeS H Finset.univ v × IncEdgeS H Finset.univ v,
              if p.1.1 < p.2.1 ∧
                  (∀ u : Fin k, H.Incident p.1.1 u → H.Incident p.2.1 u → v ≤ u) then
                2 * dotProduct (c p.1.1) (c p.2.1) * ((locAt v (idx v) p.1).1 : ℤ) *
                  ((locAt v (idx v) p.2).1 : ℤ)
              else 0) =
              ∑ p : Fin m × Fin m,
                if p.1 < p.2 then
                  2 * dotProduct (c p.1) (c p.2) * ((lam p.1).1 : ℤ) * ((lam p.2).1 : ℤ)
                else 0 := by
            have hrewrite_v : ∀ v : Fin k,
                (∑ p : IncEdgeS H Finset.univ v × IncEdgeS H Finset.univ v,
                  if p.1.1 < p.2.1 ∧
                      (∀ u : Fin k, H.Incident p.1.1 u → H.Incident p.2.1 u → v ≤ u) then
                    2 * dotProduct (c p.1.1) (c p.2.1) * ((locAt v (idx v) p.1).1 : ℤ) *
                      ((locAt v (idx v) p.2).1 : ℤ)
                  else 0) =
                ∑ q : Fin m × Fin m,
                  if H.Incident q.1 v ∧ H.Incident q.2 v ∧ q.1 < q.2 ∧
                      (∀ u : Fin k, H.Incident q.1 u → H.Incident q.2 u → v ≤ u) then
                    2 * dotProduct (c q.1) (c q.2) * ((lam q.1).1 : ℤ) * ((lam q.2).1 : ℤ)
                  else 0 := fun v ↦ by
              simp_rw [hloc_lam v]
              let embP : (IncEdgeS H Finset.univ v × IncEdgeS H Finset.univ v) ↪ (Fin m × Fin m) :=
                ⟨fun p ↦ (p.1.1, p.2.1),
                 fun p₁ p₂ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1)
                   (Subtype.ext (Prod.mk.inj h).2)⟩
              have hmap : (∑ p : IncEdgeS H Finset.univ v × IncEdgeS H Finset.univ v,
                  if p.1.1 < p.2.1 ∧
                      (∀ u : Fin k, H.Incident p.1.1 u → H.Incident p.2.1 u → v ≤ u) then
                    2 * dotProduct (c p.1.1) (c p.2.1) * ((lam p.1.1).1 : ℤ) *
                      ((lam p.2.1).1 : ℤ)
                  else 0) =
                  ∑ q ∈ (Finset.univ :
                      Finset (IncEdgeS H Finset.univ v × IncEdgeS H Finset.univ v)).map embP,
                    if q.1 < q.2 ∧
                        (∀ u : Fin k, H.Incident q.1 u → H.Incident q.2 u → v ≤ u) then
                      2 * dotProduct (c q.1) (c q.2) * ((lam q.1).1 : ℤ) * ((lam q.2).1 : ℤ)
                    else 0 :=
                (Finset.sum_map Finset.univ embP fun q ↦
                  if q.1 < q.2 ∧
                      (∀ u : Fin k, H.Incident q.1 u → H.Incident q.2 u → v ≤ u) then
                    2 * dotProduct (c q.1) (c q.2) * ((lam q.1).1 : ℤ) * ((lam q.2).1 : ℤ)
                  else 0).symm
              rw [hmap]
              refine (Finset.sum_congr rfl fun q hq ↦ ?_).trans
                (Finset.sum_subset (Finset.subset_univ _) fun q _ hnot ↦ ?_)
              · obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_map.mp hq
                have h1 : (embP (a, b)).1 = a.1 := rfl
                have h2 : (embP (a, b)).2 = b.1 := rfl
                simp [h1, h2, a.2.2, b.2.2]
              · rw [ifNeg]
                rintro ⟨hq1, hq2, _, _⟩
                exact hnot (Finset.mem_map.mpr
                  ⟨(⟨q.1, Finset.mem_univ _, hq1⟩, ⟨q.2, Finset.mem_univ _, hq2⟩),
                   Finset.mem_univ _, rfl⟩)
            simp_rw [hrewrite_v]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ⟨e, f⟩ _ ↦ ?_
            by_cases hef : e < f
            · by_cases hadj : (lineGraph H).Adj e f
              · obtain ⟨_, u₀, hu₀e, hu₀f⟩ := hadj
                let S_com := Finset.univ.filter fun u : Fin k ↦ H.Incident e u ∧ H.Incident f u
                have hS_ne : S_com.Nonempty :=
                  ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀e, hu₀f⟩⟩
                let v_min := S_com.min' hS_ne
                have hv_mem := Finset.min'_mem S_com hS_ne
                obtain ⟨_, hve, hvf⟩ := Finset.mem_filter.mp hv_mem
                rw [Finset.sum_eq_single v_min]
                · rw [ifPos ⟨hve, hvf, hef, fun u hue huf ↦
                    Finset.min'_le S_com u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hue, huf⟩)⟩,
                    ifPos hef]
                · intro v _ hv_ne
                  rw [ifNeg]
                  rintro ⟨h1, h2, _, hmin⟩
                  have hle1 : v ≤ v_min := hmin v_min hve hvf
                  have hle2 : v_min ≤ v :=
                    Finset.min'_le S_com v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1, h2⟩)
                  exact hv_ne (le_antisymm hle1 hle2)
                · intro h; exact absurd (Finset.mem_univ v_min) h
              · dsimp only
                rw [ifPos hef, hc.orthogonal hef.ne hadj, mul_zero, zero_mul, zero_mul]
                exact Finset.sum_eq_zero fun v _ ↦ by
                  rw [ifNeg]; rintro ⟨h1, h2, _, _⟩; exact hadj ⟨hef.ne, v, h1, h2⟩
            · rw [ifNeg hef]
              exact Finset.sum_eq_zero fun v _ ↦ by simp [hef]
          rw [hpart1, hpart2, hpart3]
          have hoff_sym : (∑ p : Fin m × Fin m,
              if p.1 < p.2 then
                2 * dotProduct (c p.1) (c p.2) * ((lam p.1).1 : ℤ) * ((lam p.2).1 : ℤ)
              else 0) =
              ∑ e : Fin m, ∑ f : Fin m,
                if e = f then 0
                else dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ) := by
            rw [← Finset.univ_product_univ, Finset.sum_product]
            have hsplit_ef : ∀ e f : Fin m,
                (if e = f then (0 : ℤ)
                 else dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) =
                (if e < f then dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ) else 0) +
                (if f < e then dotProduct (c f) (c e) * ((lam f).1 : ℤ) * ((lam e).1 : ℤ) else 0) :=
              fun e f ↦ by
                rcases lt_trichotomy e f with hlt | rfl | hgt
                · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
                · simp
                · simp [hgt, hgt.ne', not_lt.mpr hgt.le, dotProduct_comm (c e) (c f)]; ring
            simp_rw [hsplit_ef, Finset.sum_add_distrib]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun e f ↦ if f < e then _ else 0)]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            split_ifs <;> ring
          rw [hoff_sym]
          have hcombine : (∑ e : Fin m, (dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2 -
              2 * dotProduct g (c e) * ((lam e).1 : ℤ))) +
              (∑ e : Fin m, ∑ f : Fin m,
                if e = f then 0
                else dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) =
              (∑ e : Fin m, ∑ f : Fin m,
                dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) -
              2 * ∑ e : Fin m, dotProduct g (c e) * ((lam e).1 : ℤ) := by
            rw [Finset.sum_sub_distrib]
            have hadd_diag : ∀ e : Fin m,
                dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2 +
                (∑ f : Fin m, if e = f then 0
                  else dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) =
                ∑ f : Fin m, dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ) :=
                  fun e ↦ by
              rw [← Finset.add_sum_erase Finset.univ
                (fun f ↦ dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ))
                (Finset.mem_univ e),
                ← Finset.add_sum_erase Finset.univ (fun f ↦ if e = f then _ else _)
                  (Finset.mem_univ e)]
              simp only [↓reduceIte, zero_add, sq]
              congr 1; · ring
              · exact Finset.sum_congr rfl fun f hf ↦ by
                  rw [ifNeg (Ne.symm (Finset.ne_of_mem_erase hf))]
            have h1 : (∑ e : Fin m, dotProduct (c e) (c e) * ((lam e).1 : ℤ) ^ 2) +
                (∑ e : Fin m, ∑ f : Fin m, if e = f then 0
                  else dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) =
                ∑ e : Fin m, ∑ f : Fin m,
                  dotProduct (c e) (c f) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun e _ ↦ hadd_diag e
            rw [Finset.mul_sum]
            simp_rw [mul_assoc] at *
            linarith
          rw [add_assoc, hcombine]
          simp only [dotProduct, Φ, Pi.sub_apply]
          have hquad_d : ∀ j : Fin d,
              (∑ e : Fin m, ((lam e).1 : ℤ) * c e j - g j) *
                (∑ f : Fin m, ((lam f).1 : ℤ) * c f j - g j) =
              g j * g j +
                (∑ e : Fin m, ∑ f : Fin m,
                  c e j * c f j * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) -
                2 * ∑ e : Fin m, g j * c e j * ((lam e).1 : ℤ) := fun j ↦ by
            have hmul_sum : (∑ e : Fin m, ((lam e).1 : ℤ) * c e j) *
                (∑ f : Fin m, ((lam f).1 : ℤ) * c f j) =
                ∑ e : Fin m, ∑ f : Fin m,
                  c e j * c f j * ((lam e).1 : ℤ) * ((lam f).1 : ℤ) := by
              rw [Finset.sum_mul_sum]
              exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ by ring
            have hlin_sum : g j * ∑ e : Fin m, ((lam e).1 : ℤ) * c e j =
                ∑ e : Fin m, g j * c e j * ((lam e).1 : ℤ) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun e _ ↦ by ring
            linear_combination hmul_sum - 2 * hlin_sum
          simp_rw [hquad_d]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have hs1 : (∑ j : Fin d, ∑ e : Fin m, ∑ f : Fin m,
              c e j * c f j * ((lam e).1 : ℤ) * ((lam f).1 : ℤ)) =
              ∑ e : Fin m, ∑ f : Fin m,
                (∑ j : Fin d, c e j * c f j) * ((lam e).1 : ℤ) * ((lam f).1 : ℤ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            simp [Finset.sum_mul]
          have hs2 : (∑ j : Fin d, 2 * ∑ e : Fin m, g j * c e j * ((lam e).1 : ℤ)) =
              2 * ∑ e : Fin m, (∑ j : Fin d, g j * c e j) * ((lam e).1 : ℤ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
            simp [Finset.sum_mul]
          rw [hs1, hs2]; ring
        have hmin0 : ∀ idx : (∀ v : Fin k, Fin (T_arr.dims v)), T_arr.entry idx ≠ 0 →
            0 ≤ ∑ v : Fin k, w_wt v (idx v) := by
          intro idx hnz
          have hcons : ∀ (e : Fin m) (he : e ∈ (Finset.univ : Finset (Fin m))),
              locAt (H.src e) (idx (H.src e)) ⟨e, he, .inl rfl⟩ =
              locAt (H.dst e) (idx (H.dst e)) ⟨e, he, .inr rfl⟩ := by
            by_contra hnot
            exact hnz (by dsimp [T_arr, multigraphSubArray]; rw [ifNeg hnot])
          rw [hw_sum_eq idx hcons]
          exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
        set T_g : TensorArray k F :=
          ⟨T_arr.dims, T_arr.dims_pos,
           fun idx ↦ if ∑ v : Fin k, w_wt v (idx v) = 0 then T_arr.entry idx else 0⟩
        have hdeg_Tg : PaperLib.TensorSemiring.DegeneratesTo
            (ofArray T_g) (multigraphTensor F H q) := by
          rw [← hT_eq]
          exact PaperLib.TensorSemiring.degeneratesTo_of_weights T_arr w_wt 0 hmin0
        let lamEquiv : Fin R ≃ {lam : Fin m → Fin q // lam ∈ F_g} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
        let emb_v (v : Fin k) (r : Fin R) : Fin (T_g.dims v) :=
          localCoordSEquiv H Finset.univ q v fun e ↦ (lamEquiv r).1 e.1
        have hemb_inj : ∀ v : Fin k, Function.Injective (emb_v v) := by
          intro v r₁ r₂ heq
          have hfun := (localCoordSEquiv H Finset.univ q v).injective heq
          set lam₁ := (lamEquiv r₁).1
          set lam₂ := (lamEquiv r₂).1
          have hinc_eq : ∀ (e : Fin m), H.Incident e v → lam₁ e = lam₂ e := fun e hinc ↦
            congrFun hfun ⟨e, Finset.mem_univ e, hinc⟩
          have hΦ₁ : Φ lam₁ = g := (Finset.mem_filter.mp (lamEquiv r₁).2).2
          have hΦ₂ : Φ lam₂ = g := (Finset.mem_filter.mp (lamEquiv r₂).2).2
          let NonInc : Finset (Fin m) := Finset.univ.filter fun e : Fin m ↦ ¬ H.Incident e v
          have hNonInc_le : NonInc.card ≤ d := by
            have hdeg_ge : ℓ ≤ (Finset.univ.filter fun e : Fin m ↦ H.Incident e v).card := by
              rw [← multigraphCutSize_singleton H v]
              exact Finset.inf'_le (multigraphCutSize H) (singleton_mem_properCuts v)
            have htot := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin m))) (p := fun e ↦ H.Incident e v)
            rw [Finset.card_univ, Fintype.card_fin] at htot
            dsimp [NonInc, d]; omega
          have hli := hc.generalPosition NonInc hNonInc_le
          have hlin0 : ∑ e : NonInc, (((lam₁ e.1).1 : ℤ) - ((lam₂ e.1).1 : ℤ)) • c e.1 = 0 := by
            funext j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            have hdiff := congrFun (hΦ₁.trans hΦ₂.symm) j
            dsimp [Φ] at hdiff
            have hsub_sum : ∑ e : Fin m, (((lam₁ e).1 : ℤ) - ((lam₂ e).1 : ℤ)) * c e j = 0 := by
              simp only [sub_mul, Finset.sum_sub_distrib, hdiff, sub_self]
            rw [Finset.sum_coe_sort NonInc
              (fun e ↦ (((lam₁ e).1 : ℤ) - ((lam₂ e).1 : ℤ)) * c e j)]
            rw [← hsub_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun e : Fin m ↦ ¬ H.Incident e v)]
            have h0 : ∑ e ∈ Finset.univ.filter (fun e : Fin m ↦ ¬ ¬ H.Incident e v),
                (((lam₁ e).1 : ℤ) - ((lam₂ e).1 : ℤ)) * c e j = 0 :=
              Finset.sum_eq_zero fun e he ↦ by
                have hinc : H.Incident e v := not_not.mp (Finset.mem_filter.mp he).2
                rw [hinc_eq e hinc, sub_self, zero_mul]
            dsimp [NonInc]; rw [h0, add_zero]
          have hall0 := (linearIndependent_iff'.mp hli) Finset.univ _ hlin0
          have hlam_eq : lam₁ = lam₂ := funext fun e ↦ by
            by_cases hinc : H.Incident e v
            · exact hinc_eq e hinc
            · have hz := hall0 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hinc⟩⟩
                (Finset.mem_univ _)
              exact Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp hz))
          exact lamEquiv.injective (Subtype.ext hlam_eq)
        have hR_le_Tg : (R : TensorSemiring k F) ≤ ofArray T_g := by
          rw [PaperLib.TensorSemiring.natCast_eq_diagTensor,
            PaperLib.TensorSemiring.diagTensor_pos hR_pos]
          refine PaperLib.TensorSemiring.ofArray_le_ofArray_of_restrictsTo ?_
          let L_proj : ∀ v : Fin k, Matrix (Fin R) (Fin (T_g.dims v)) F :=
            fun v ↦ Matrix.of fun r j ↦ if j = emb_v v r then 1 else 0
          refine ⟨L_proj, ?_⟩
          apply applyLocal_eq_of_entry
          intro r_idx
          dsimp only [PaperLib.TensorArray.diagArray_dims] at r_idx
          let j₀ : ∀ v : Fin k, Fin (T_g.dims v) := fun v ↦ emb_v v (r_idx v)
          rw [Finset.sum_eq_single j₀]
          · have hprod1 : ∏ v : Fin k, L_proj v (r_idx v) (j₀ v) = 1 :=
              Finset.prod_eq_one fun v _ ↦ by simp [L_proj, Matrix.of_apply, j₀]
            rw [hprod1, mul_one, show (diagArray (R := F) k R hR_pos).entry r_idx = _ from
              PaperLib.TensorArray.diagArray_entry_eq_ite hR_pos r_idx]
            by_cases hall : ∀ v : Fin k, r_idx v = r_idx v_zero
            · rw [ifPos hall]
              set r₀ := r_idx v_zero
              have hj₀_eq : ∀ v : Fin k, j₀ v = emb_v v r₀ := fun v ↦ by simp [j₀, hall v]
              have hcons : ∀ (e : Fin m) (he : e ∈ (Finset.univ : Finset (Fin m))),
                  locAt (H.src e) (j₀ (H.src e)) ⟨e, he, .inl rfl⟩ =
                  locAt (H.dst e) (j₀ (H.dst e)) ⟨e, he, .inr rfl⟩ := fun e _ ↦ by
                simp [locAt, hj₀_eq, emb_v]
              have hlam_eq : (fun e : Fin m ↦
                  locAt (H.src e) (j₀ (H.src e)) ⟨e, Finset.mem_univ e, .inl rfl⟩) =
                  (lamEquiv r₀).1 := funext fun e ↦ by simp [locAt, hj₀_eq, emb_v]
              have hw0 : ∑ v : Fin k, w_wt v (j₀ v) = 0 := by
                rw [hw_sum_eq j₀ hcons, hlam_eq,
                  (Finset.mem_filter.mp (lamEquiv r₀).2).2, sub_self, dotProduct_zero]
              dsimp [T_g]; rw [ifPos hw0]
              dsimp [T_arr, multigraphSubArray]; rw [ifPos hcons]
            · rw [ifNeg hall]
              by_contra hnz
              dsimp [T_g] at hnz
              have hw0 : ∑ v : Fin k, w_wt v (j₀ v) = 0 := by
                by_contra hne; exact hnz (ifNeg hne)
              rw [ifPos hw0] at hnz
              have hcons : ∀ (e : Fin m) (he : e ∈ (Finset.univ : Finset (Fin m))),
                  locAt (H.src e) (j₀ (H.src e)) ⟨e, he, .inl rfl⟩ =
                  locAt (H.dst e) (j₀ (H.dst e)) ⟨e, he, .inr rfl⟩ := by
                by_contra hnot
                exact hnz (by dsimp [T_arr, multigraphSubArray]; rw [ifNeg hnot])
              set lam₀ : Fin m → Fin q := fun e ↦
                locAt (H.src e) (j₀ (H.src e)) ⟨e, Finset.mem_univ e, .inl rfl⟩
              have hnorm0 := (hw_sum_eq j₀ hcons).symm.trans hw0
              have hΦ0 : Φ lam₀ = g := by
                funext j
                have hsq : ∑ i : Fin d, ((Φ lam₀ - g) i) ^ 2 = 0 := by
                  simpa [dotProduct, sq] using hnorm0
                have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq
                  j (Finset.mem_univ j)
                exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)
              have hmem_Fg : lam₀ ∈ F_g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦ0⟩
              let r_star : Fin R := lamEquiv.symm ⟨lam₀, hmem_Fg⟩
              have hlam_star : (lamEquiv r_star).1 = lam₀ := by simp [r_star]
              apply hall; intro v
              have hv_eq : ∀ w : Fin k, r_idx w = r_star := fun w ↦ hemb_inj w <| by
                apply (localCoordSEquiv H Finset.univ q w).symm.injective
                have hrhs : (localCoordSEquiv H Finset.univ q w).symm (emb_v w r_star) =
                    fun x ↦ (lamEquiv r_star).1 x.1 :=
                  (localCoordSEquiv H Finset.univ q w).symm_apply_apply _
                rw [hrhs]
                funext ⟨e, he, hinc⟩
                change locAt w (j₀ w) ⟨e, he, hinc⟩ = (lamEquiv r_star).1 e
                rw [hlam_star]
                rcases hinc with rfl | rfl
                · rfl
                · exact (hcons e he).symm
              exact (hv_eq v).trans (hv_eq v_zero).symm
          · intro j _ hj_ne
            obtain ⟨v, hv⟩ : ∃ v : Fin k, j v ≠ j₀ v := by
              by_contra hall; push Not at hall; exact hj_ne (funext hall)
            rw [Finset.prod_eq_zero (Finset.mem_univ v)
              (by simp [L_proj, Matrix.of_apply, j₀, hv]), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdeg_R : PaperLib.TensorSemiring.DegeneratesTo
            (R : TensorSemiring k F) (multigraphTensor F H q) :=
          (PaperLib.TensorSemiring.DegeneratesTo.of_le hR_le_Tg).trans hdeg_Tg
        obtain ⟨a, ha_ord⟩ := hdeg_R
        let h_N (N : ℕ) : ℕ := (a * N + k - 1).choose (k - 1)
        let t_N (N : ℕ) : ℕ := Nat.log q (h_N N) + 1
        have hRN_sub : ∀ N : ℕ, 1 ≤ N →
            R ^ N ≤ tensorSubrank ((multigraphTensor F H 2) ^ (s * (N + t_N N))) := by
          intro N _
          rw [PaperLib.TensorSemiring.le_tensorSubrank_iff]
          have hbini := ha_ord.pow_le_choose_mul N
          have hh_lt : h_N N < q ^ t_N N := Nat.lt_pow_succ_log_self (by omega) (h_N N)
          have hh_le_tree : (h_N N : TensorSemiring k F) ≤ (multigraphTensor F H q) ^ t_N N := by
            calc (h_N N : TensorSemiring k F)
                ≤ ((q ^ t_N N : ℕ) : TensorSemiring k F) :=
                  PaperLib.StrassenPreorder.natCast_le_natCast hh_lt.le
              _ = (q : TensorSemiring k F) ^ t_N N := by simp
              _ ≤ (multigraphTensor F H q) ^ t_N N :=
                  PaperLib.StrassenPreorder.pow_le_pow_left
                    (lem_tree_diagonal F H hconn hq2) (t_N N)
          calc ((R ^ N : ℕ) : TensorSemiring k F)
              = (R : TensorSemiring k F) ^ N := by simp
            _ ≤ (h_N N : TensorSemiring k F) * (multigraphTensor F H q) ^ N := hbini
            _ ≤ (multigraphTensor F H q) ^ t_N N * (multigraphTensor F H q) ^ N :=
                PaperLib.IsStrassenPreorder.mul_le_mul_right _ _ hh_le_tree _
            _ = (multigraphTensor F H q) ^ (N + t_N N) := by rw [← pow_add, add_comm]
            _ = (multigraphTensor F H 2) ^ (s * (N + t_N N)) := by
                dsimp [q]; rw [← multigraphTensor_pow F H (by decide) s, pow_mul]
        have htN_div_zero : Filter.Tendsto (fun N : ℕ ↦ (t_N N : ℝ) / (N : ℝ))
            Filter.atTop (nhds 0) := by
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          let maj (N : ℕ) : ℝ :=
            (1 / (N : ℝ)) + ((k - 1 : ℕ) : ℝ) / Real.log 2 *
              (Real.log ((a + k + 1 : ℕ) : ℝ) / (N : ℝ) + 2 * (Real.sqrt (N : ℝ))⁻¹)
          have hmaj_tend : Filter.Tendsto maj Filter.atTop
              (nhds (0 + ((k - 1 : ℕ) : ℝ) / Real.log 2 * (0 + 2 * 0))) := by
            refine Filter.Tendsto.add (by simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
              (Filter.Tendsto.const_mul _ (Filter.Tendsto.add ?_ ?_))
            · simpa [div_eq_mul_inv] using
                tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
            · refine Filter.Tendsto.const_mul 2 (tendsto_inv_atTop_zero.comp ?_)
              exact Filter.tendsto_atTop_atTop.mpr fun b ↦
                ⟨Nat.ceil (max 0 b ^ 2), fun N hN' ↦ by
                  by_cases hb : b ≤ 0
                  · exact hb.trans (Real.sqrt_nonneg _)
                  · push Not at hb
                    have hle : b ^ 2 ≤ (N : ℝ) := by
                      calc b ^ 2 = (max 0 b) ^ 2 := by rw [max_eq_right hb.le]
                        _ ≤ (Nat.ceil ((max 0 b) ^ 2) : ℝ) := Nat.le_ceil _
                        _ ≤ (N : ℝ) := by exact_mod_cast hN'
                    simpa [Real.sqrt_sq hb.le] using Real.sqrt_le_sqrt hle⟩
          simp only [mul_zero, add_zero] at hmaj_tend
          refine squeeze_zero'
            ((Filter.eventually_ge_atTop 1).mono fun N _ ↦ by positivity) ?_ hmaj_tend
          filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
          have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          have hhN_pos : 1 ≤ h_N N := Nat.choose_pos (by omega)
          have hlogq_le : (Nat.log q (h_N N) : ℝ) * Real.log 2 ≤ Real.log (h_N N : ℝ) := by
            have hpow_le : 2 ^ Nat.log q (h_N N) ≤ h_N N :=
              (Nat.pow_le_pow_left hq2 _).trans (Nat.pow_log_le_self q (by omega))
            have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hpow_le :
              ((2 ^ Nat.log q (h_N N) : ℕ) : ℝ) ≤ (h_N N : ℝ))
            simpa [Real.log_pow] using h1
          have hhN_bound : h_N N ≤ ((a + k + 1) * N) ^ (k - 1) := by
            refine (choose_le_add_one_pow' (a * N + k - 1) (k - 1)).trans
              (Nat.pow_le_pow_left ?_ (k - 1))
            calc a * N + k - 1 + 1 = a * N + k := by omega
              _ ≤ a * N + (k + 1) * N := by nlinarith
              _ = (a + k + 1) * N := by ring
          have hlog_N : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
            have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR_pos
            calc Real.log (N : ℝ) = Real.log ((Real.sqrt (N : ℝ)) ^ 2) := by
                  rw [Real.sq_sqrt hNR_pos.le]
              _ = 2 * Real.log (Real.sqrt (N : ℝ)) := by rw [Real.log_pow]; push_cast; ring
              _ ≤ 2 * (Real.sqrt (N : ℝ) - 1) :=
                  mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hsq_pos) (by positivity)
              _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith
          have hlog_hN : Real.log (h_N N : ℝ) ≤
              ((k - 1 : ℕ) : ℝ) * (Real.log ((a + k + 1 : ℕ) : ℝ) + 2 * Real.sqrt (N : ℝ)) := by
            have hp1 : (0 : ℝ) < (h_N N : ℝ) := by exact_mod_cast hhN_pos
            have hp2 : (0 : ℝ) < ((a + k + 1 : ℕ) : ℝ) := by positivity
            calc Real.log (h_N N : ℝ)
                ≤ Real.log ((((a + k + 1 : ℕ) : ℝ) * (N : ℝ)) ^ (k - 1)) :=
                  Real.log_le_log hp1 (by exact_mod_cast hhN_bound)
              _ = ((k - 1 : ℕ) : ℝ) * (Real.log ((a + k + 1 : ℕ) : ℝ) + Real.log (N : ℝ)) := by
                  rw [Real.log_pow, Real.log_mul hp2.ne' hNR_pos.ne']
              _ ≤ ((k - 1 : ℕ) : ℝ) * (Real.log ((a + k + 1 : ℕ) : ℝ) + 2 * Real.sqrt (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          have htN_le : (t_N N : ℝ) ≤ 1 + Real.log (h_N N : ℝ) / Real.log 2 := by
            dsimp [t_N]; push_cast
            rw [add_comm]
            gcongr
            rwa [le_div_iff₀ hlog2_pos]
          have hsq_div : Real.sqrt (N : ℝ) / (N : ℝ) = (Real.sqrt (N : ℝ))⁻¹ := by
            have hsq_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNR_pos).ne'
            field_simp [hNR_pos.ne', hsq_ne]
            exact Real.sq_sqrt hNR_pos.le
          calc (t_N N : ℝ) / (N : ℝ)
              ≤ (1 + (((k - 1 : ℕ) : ℝ) *
                  (Real.log ((a + k + 1 : ℕ) : ℝ) + 2 * Real.sqrt (N : ℝ))) / Real.log 2) /
                  (N : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ hNR_pos.le
                exact htN_le.trans (add_le_add_right
                  (div_le_div_of_nonneg_right hlog_hN hlog2_pos.le) 1)
            _ = maj N := by
                dsimp [maj]
                have h1 : (Real.sqrt (N : ℝ) / (N : ℝ)) = (Real.sqrt (N : ℝ))⁻¹ := hsq_div
                rw [← h1]
                field_simp [hNR_pos.ne', hlog2_pos.ne']
        have hexp_tend : Filter.Tendsto
            (fun N : ℕ ↦ (N : ℝ) / ((s : ℝ) * ((N : ℝ) + (t_N N : ℝ))))
            Filter.atTop (nhds ((s : ℝ)⁻¹)) := by
          have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
          have hden : Filter.Tendsto (fun N : ℕ ↦ (s : ℝ) * (1 + (t_N N : ℝ) / (N : ℝ)))
              Filter.atTop (nhds ((s : ℝ) * (1 + 0))) :=
            tendsto_const_nhds.mul (tendsto_const_nhds.add htN_div_zero)
          rw [add_zero, mul_one] at hden
          refine (hden.inv₀ hsR_pos.ne').congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
          have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          field_simp [hNR_pos.ne', hsR_pos.ne']
        have hR_rpow_le : (R : ℝ) ^ ((s : ℝ)⁻¹) ≤ asymptoticSubrank (multigraphTensor F H 2) := by
          have hR_pos_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
          have htend_R : Filter.Tendsto
              (fun N : ℕ ↦ (R : ℝ) ^ ((N : ℝ) / ((s : ℝ) * ((N : ℝ) + (t_N N : ℝ)))))
              Filter.atTop (nhds ((R : ℝ) ^ ((s : ℝ)⁻¹))) :=
            (Real.continuous_const_rpow hR_pos_R.ne').continuousAt.tendsto.comp hexp_tend
          refine le_of_tendsto htend_R ((Filter.eventually_ge_atTop 1).mono fun N hN1 ↦ ?_)
          have hsub := hRN_sub N hN1
          set M_N := s * (N + t_N N)
          have hMN_pos : 1 ≤ M_N := by dsimp [M_N]; nlinarith
          have hrpow := PaperLib.TensorSemiring.rpow_tensorSubrank_le_asymptoticSubrank
            (multigraphTensor F H 2) hMN_pos
          refine (le_trans ?_ (Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast hsub : ((R ^ N : ℕ) : ℝ) ≤ _) (by positivity))).trans hrpow
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos_R.le]
          dsimp [M_N]; push_cast; rw [div_eq_mul_inv]
        have hCR_ge : ((2 : ℝ) ^ ℓ) ^ s ≤ (C_const : ℝ) * (R : ℝ) := by
          have hcast : ((q ^ m : ℕ) : ℝ) ≤ ((C_const * q ^ d * R : ℕ) : ℝ) :=
            by exact_mod_cast hqm_le
          have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := by positivity
          have hqm_split : ((q ^ m : ℕ) : ℝ) = ((q ^ d : ℕ) : ℝ) * (((2 : ℝ) ^ ℓ) ^ s) := by
            have hm_eq : m = d + ℓ := by dsimp [d, ℓ] at hd1 ⊢; omega
            rw [hm_eq, pow_add, Nat.cast_mul]
            dsimp [q]; push_cast
            congr 1
            rw [← pow_mul, ← pow_mul, mul_comm]
          rw [hqm_split] at hcast
          push_cast at hcast ⊢
          nlinarith
        refine le_trans ?_ hR_rpow_le
        have h1 : (((2 : ℝ) ^ ℓ) ^ s * (C_const : ℝ)⁻¹) ≤ (R : ℝ) := by
          rw [mul_inv_le_iff₀ (by positivity), mul_comm]; exact hCR_ge
        calc (2 : ℝ) ^ ℓ * ((C_const : ℝ)⁻¹) ^ ((s : ℝ)⁻¹)
            = (((2 : ℝ) ^ ℓ) ^ s * (C_const : ℝ)⁻¹) ^ ((s : ℝ)⁻¹) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.pow_rpow_inv_natCast (by positivity) (by omega)]
          _ ≤ (R : ℝ) ^ ((s : ℝ)⁻¹) :=
              Real.rpow_le_rpow (by positivity) h1 (by positivity)
      have hlim_s : Filter.Tendsto
          (fun s : ℕ ↦ (2 : ℝ) ^ ℓ * ((C_const : ℝ)⁻¹) ^ (((s + 1 : ℕ) : ℝ)⁻¹))
          Filter.atTop (nhds ((2 : ℝ) ^ ℓ * ((C_const : ℝ)⁻¹) ^ (0 : ℝ))) :=
        Filter.Tendsto.const_mul _ <|
          ((Real.continuous_const_rpow (inv_ne_zero (by positivity))).tendsto 0).comp <|
            (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      rw [Real.rpow_zero, mul_one] at hlim_s
      have haQ_ge : (2 : ℝ) ^ ℓ ≤ asymptoticSubrank (multigraphTensor F H 2) :=
        le_of_tendsto' hlim_s fun s ↦ hs_bound (s + 1) (Nat.succ_pos s)
      have hlog := Real.log_le_log (by positivity) haQ_ge
      rw [Real.log_pow] at hlog
      dsimp [Real.logb]
      rwa [le_div_iff₀ (Real.log_pos one_lt_two)]
    · have hk_eq2 : k = 2 := by omega
      subst hk_eq2
      have hsrc0_dst1 : ∀ e : Fin m, H.src e = 0 ∧ H.dst e = 1 := fun e ↦ by
        have hlt := H.src_lt_dst e
        have hs := (H.src e).2; have hd := (H.dst e).2
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      have hT_eq : multigraphTensor F H 2 = ((2 ^ m : ℕ) : TensorSemiring 2 F) := by
        rw [multigraphTensor_eq_prod]
        have hall : ∀ e : Fin m, edgeTensor F 2 (H.src e) (H.dst e) 2 = edgeTensor F 2 0 1 2 :=
          fun e ↦ by rw [(hsrc0_dst1 e).1, (hsrc0_dst1 e).2]
        simp_rw [hall, Finset.prod_const, Finset.card_fin]
        have hpow : ∀ r : ℕ, (edgeTensor F 2 0 1 2) ^ r = edgeTensor F 2 0 1 (2 ^ r) := by
          intro r; induction r with
          | zero => simp
          | succ r ih =>
            rw [pow_succ, ih, edgeTensor_mul_eq F (Nat.one_le_pow r 2 (by decide))
              (by decide), pow_succ]
        rw [hpow m]
        have hpos : 0 < 2 ^ m := Nat.one_le_pow m 2 (by decide)
        rw [edgeTensor_pos F 2 0 1 hpos, PaperLib.TensorSemiring.natCast_eq_diagTensor,
          PaperLib.TensorSemiring.diagTensor_pos hpos]
        have huniv2 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by
          ext x; rcases x with ⟨_ | _ | n, hn⟩ <;> simp; omega
        rw [huniv2]
        exact PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv
          (subsetGhzArray_univ_eq_diagArray 2 hpos)
      have hsub_ge : ((2 ^ m : ℕ) : ℝ) ≤ asymptoticSubrank (multigraphTensor F H 2) := by
        have h1 : 2 ^ m ≤ tensorSubrank (multigraphTensor F H 2) :=
          PaperLib.TensorSemiring.le_tensorSubrank_iff.mpr (hT_eq ▸ le_rfl)
        have h2 : (tensorSubrank (multigraphTensor F H 2) : ℝ) ≤
            asymptoticSubrank (multigraphTensor F H 2) := by
          simpa using PaperLib.TensorSemiring.rpow_tensorSubrank_le_asymptoticSubrank
            (multigraphTensor F H 2) (le_rfl : 1 ≤ 1)
        exact (Nat.cast_le.mpr h1).trans h2
      have hℓ_le_m : ℓ ≤ m :=
        (Finset.inf'_le (multigraphCutSize H) (singleton_mem_properCuts 0)).trans
          ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin m))
      have haQ_ge : (2 : ℝ) ^ ℓ ≤ asymptoticSubrank (multigraphTensor F H 2) := by
        calc (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hℓ_le_m
          _ = ((2 ^ m : ℕ) : ℝ) := by simp
          _ ≤ asymptoticSubrank (multigraphTensor F H 2) := hsub_ge
      have hlog := Real.log_le_log (by positivity) haQ_ge
      rw [Real.log_pow] at hlog
      dsimp [Real.logb]
      rwa [le_div_iff₀ (Real.log_pos one_lt_two)]
  · classical
    have hℓ_zero : ℓ = 0 := by
      let x₀ : Fin k := ⟨0, by omega⟩
      let Comp : Finset (Fin k) := Finset.univ.filter fun y ↦ H.toSimpleGraph.Reachable x₀ y
      have hx₀_mem : x₀ ∈ Comp :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩
      have hComp_ne : Comp ≠ Finset.univ := by
        intro huniv
        apply hconn
        refine ⟨fun u v ↦ ?_⟩
        have hu : H.toSimpleGraph.Reachable x₀ u :=
          (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ u)).2
        have hv : H.toSimpleGraph.Reachable x₀ v :=
          (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ v)).2
        exact hu.symm.trans hv
      have hComp_cut : Comp ∈ properCuts k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x₀, hx₀_mem⟩, hComp_ne⟩
      have hcut0 : multigraphCutSize H Comp = 0 := by
        rw [multigraphCutSize_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro e _ (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hr1 := (Finset.mem_filter.mp h1).2
          have hadj : H.toSimpleGraph.Adj (H.src e) (H.dst e) := ⟨e, .inl ⟨rfl, rfl⟩⟩
          exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1.trans hadj.reachable⟩)
        · have hr2 := (Finset.mem_filter.mp h2).2
          have hadj : H.toSimpleGraph.Adj (H.dst e) (H.src e) := ⟨e, .inr ⟨rfl, rfl⟩⟩
          exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2.trans hadj.reachable⟩)
      exact Nat.eq_zero_of_le_zero ((Finset.inf'_le (multigraphCutSize H) hComp_cut).trans_eq hcut0)
    rw [hℓ_zero, Nat.cast_zero]
    exact Real.logb_nonneg one_lt_two haQ_pos

/-! ### Theorem B.5 (`thm:mincut-subrank`): Weighted Minimum-Cut Equality -/

/-- **Theorem B.5 (`thm:mincut-subrank`)**: for every field `F` and every dimension matrix `Q` of
order `n ≥ 2` with logarithmic edge-weight matrix `W = logWeightMatrix Q`,
`log_2 aQ_F(WT(Q)) = MinCut(W)`. -/
theorem thm_mincut_subrank (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q) :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    Real.logb 2 (asymptoticSubrank (weightedGraphTensor F Q)) = minCut (logWeightMatrix Q) := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  set W := logWeightMatrix Q
  have hW : IsWeightMatrix W := isWeightMatrix_logWeightMatrix hQ
  set T := weightedGraphTensor F Q
  have haQ_pos : 1 ≤ asymptoticSubrank T :=
    PaperLib.TensorSemiring.asymptoticSubrank_pos_of_ne_zero (weightedGraphTensor_ne_zero F hQ)
  have hupper : Real.logb 2 (asymptoticSubrank T) ≤ minCut W := by
    obtain ⟨S_min, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_inf' properCuts_nonempty (cutWeight W)
    obtain ⟨hS_ne, hS_ne_univ⟩ := (Finset.mem_filter.mp hS_mem).2
    have hS_set_ne : (S_min : Set (Fin n)).Nonempty := by simpa using hS_ne
    have hSc_set_ne : (S_min : Set (Fin n))ᶜ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      exact hS_ne_univ (Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_univ x,
        fun _ ↦ by have : x ∈ (S_min : Set (Fin n)) := hemp ▸ trivial; exact this⟩)
    have hseq : ∀ N : ℕ, 1 ≤ N →
        (tensorSubrank (T ^ N) : ℝ) ^ (N : ℝ)⁻¹ ≤ (2 : ℝ) ^ minCut W := by
      intro N hN
      have hfr_ge := PaperLib.TensorSemiring.tensorSubrank_le_flatteningRank
        hS_set_ne hSc_set_ne (T ^ N)
      change _ ≤ flatteningRank (S_min : Set (Fin n)) (T ^ N) at hfr_ge
      have hfr_pow : ∀ M : ℕ, 1 ≤ M → flatteningRank (S_min : Set (Fin n)) (T ^ M) =
          (flatteningRank (S_min : Set (Fin n)) T) ^ M := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ r _ ih =>
          rw [pow_succ]
          exact (PaperLib.TensorSemiring.flatteningRank_mul _ _ _).trans
            ((congrArg (· * _) ih).trans (pow_succ _ _).symm)
      rw [hfr_pow N hN] at hfr_ge
      have hcast : (tensorSubrank (T ^ N) : ℝ) ≤
          (((flatteningRank (S_min : Set (Fin n)) T) ^ N : ℕ) : ℝ) := by exact_mod_cast hfr_ge
      rw [Nat.cast_pow, (lem_cut_flattening F hQ S_min).2, hS_eq.symm] at hcast
      calc (tensorSubrank (T ^ N) : ℝ) ^ (N : ℝ)⁻¹
          ≤ (((2 : ℝ) ^ minCut W) ^ N) ^ (N : ℝ)⁻¹ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (by positivity)
        _ = (2 : ℝ) ^ minCut W := Real.pow_rpow_inv_natCast (by positivity) (by omega)
    have haQ_le : asymptoticSubrank T ≤ (2 : ℝ) ^ minCut W :=
      le_of_tendsto (PaperLib.TensorSemiring.tendsto_asymptoticSubrank T)
        ((Filter.eventually_ge_atTop 1).mono hseq)
    have hlog := Real.log_le_log (by linarith) haQ_le
    rw [Real.log_rpow zero_lt_two] at hlog
    dsimp [Real.logb]
    rwa [div_le_iff₀ (Real.log_pos one_lt_two)]
  refine le_antisymm hupper (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨s, hs_gt⟩ := exists_nat_gt (((upperPairs n).card : ℝ) / ε + 1)
  have hs1 : 1 ≤ s := by
    have : 0 ≤ ((upperPairs n).card : ℝ) / ε := by positivity
    exact_mod_cast (show (1 : ℝ) < (s : ℝ) by linarith).le
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  let mult (p : Fin n × Fin n) : ℕ := ⌊(s : ℝ) * W p.1 p.2⌋₊
  let E_s := Σ p : {p : Fin n × Fin n // p ∈ upperPairs n}, Fin (mult p.1)
  set m_s := Fintype.card E_s
  let eEquiv : Fin m_s ≃ E_s := (Fintype.equivFin E_s).symm
  let H_s : LooplessMultigraph n m_s :=
    { src := fun e ↦ (eEquiv e).1.1.1
      dst := fun e ↦ (eEquiv e).1.1.2
      src_lt_dst := fun e ↦ mem_upperPairs.mp (eEquiv e).1.2 }
  have hHs_le : multigraphTensor F H_s 2 ≤ T ^ s := by
    let Q_s : Matrix (Fin n) (Fin n) ℕ :=
      Matrix.of fun i j ↦ if i = j then 1 else 2 ^ ⌊(s : ℝ) * W i j⌋₊
    have hQs_dim : IsDimMatrix Q_s :=
      { symm := by
          ext i j; simp only [Q_s, Matrix.transpose_apply, Matrix.of_apply]
          by_cases hij : j = i
          · subst hij; simp
          · rw [ifNeg hij, ifNeg (Ne.symm hij), Matrix.IsSymm.ext_iff.mp hW.symm j i]
        diag_one := fun i ↦ by simp [Q_s]
        entry_pos := fun i j ↦ by
          simp only [Q_s, Matrix.of_apply]
          split_ifs
          · exact le_rfl
          · exact Nat.one_le_pow _ 2 (by decide) }
    have hHs_eq : multigraphTensor F H_s 2 = weightedGraphTensor F Q_s := by
      rw [multigraphTensor_eq_prod, weightedGraphTensor_eq_prod, ← eEquiv.symm.prod_comp]
      have hsimp : ∀ x : E_s,
          edgeTensor F n (H_s.src (eEquiv.symm x)) (H_s.dst (eEquiv.symm x)) 2 =
            edgeTensor F n x.1.1.1 x.1.1.2 2 := fun x ↦ by simp [H_s]
      simp_rw [hsimp]
      rw [Fintype.prod_sigma]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_coe_sort (upperPairs n)
        (fun p ↦ edgeTensor F n p.1 p.2 2 ^ mult p)]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_ne := (mem_upperPairs.mp hp).ne
      simp only [Q_s, Matrix.of_apply, mult]
      rw [ifNeg hp_ne]
      induction ⌊(s : ℝ) * W p.1 p.2⌋₊ with
      | zero => simp
      | succ c ih =>
        rw [pow_succ, ih, edgeTensor_mul_eq F (Nat.one_le_pow c 2 (by decide)) (by decide),
          pow_succ]
    have hT_pow : ∀ r : ℕ, T ^ r = weightedGraphTensor F (Matrix.of fun i j ↦ (Q i j) ^ r) := by
      intro r
      induction r with
      | zero =>
        simp only [pow_zero]
        rw [weightedGraphTensor_eq_prod]
        exact (Finset.prod_eq_one fun p _ ↦ edgeTensor_one F p.1 p.2).symm
      | succ r ih =>
        rw [pow_succ, ih]
        dsimp only [T]
        have hQr : IsDimMatrix (Matrix.of fun i j ↦ (Q i j) ^ r) :=
          ⟨by ext i j; simp [Matrix.IsSymm.ext_iff.mp hQ.symm j i],
           fun i ↦ by simp [hQ.diag_one i],
           fun i j ↦ by simp only [Matrix.of_apply]; exact Nat.one_le_pow r _ (hQ.entry_pos i j)⟩
        rw [(lem_graph_multiplicative F).1 hQr hQ]
        rfl
    rw [hHs_eq, hT_pow s]
    refine (lem_graph_multiplicative F).2.1 hQs_dim fun i j hij ↦ ?_
    simp only [Q_s, Matrix.of_apply]
    rw [ifNeg hij.ne]
    have hR_le : ((2 ^ ⌊(s : ℝ) * W i j⌋₊ : ℕ) : ℝ) ≤ (((Q i j) ^ s : ℕ) : ℝ) := by
      have hfl_le : (⌊(s : ℝ) * W i j⌋₊ : ℝ) ≤ (s : ℝ) * W i j :=
        Nat.floor_le (mul_nonneg hsR_pos.le (hW.nonneg i j))
      have hQij_pos : (0 : ℝ) < (Q i j : ℝ) := by exact_mod_cast hQ.entry_pos i j
      calc ((2 ^ ⌊(s : ℝ) * W i j⌋₊ : ℕ) : ℝ)
          = (2 : ℝ) ^ (⌊(s : ℝ) * W i j⌋₊ : ℝ) := by
            rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ (2 : ℝ) ^ ((s : ℝ) * W i j) := Real.rpow_le_rpow_of_exponent_le one_le_two hfl_le
        _ = ((2 : ℝ) ^ W i j) ^ (s : ℝ) := by rw [mul_comm, Real.rpow_mul zero_le_two]
        _ = (Q i j : ℝ) ^ (s : ℝ) := by
            simp only [W, logWeightMatrix_apply]
            rw [Real.rpow_logb zero_lt_two (by norm_num) hQij_pos]
        _ = (((Q i j) ^ s : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
    exact_mod_cast hR_le
  have hlog_ge : (multigraphMinCut H_s : ℝ) ≤
      (s : ℝ) * Real.logb 2 (asymptoticSubrank T) := by
    rw [← lem_multigraph_mincut F H_s]
    have hmono := PaperLib.TensorSemiring.asymptoticSubrank_mono hHs_le
    rw [PaperLib.TensorSemiring.asymptoticSubrank_pow hs1] at hmono
    have haQ_Hs_pos : 1 ≤ asymptoticSubrank (multigraphTensor F H_s 2) :=
      PaperLib.TensorSemiring.asymptoticSubrank_pos_of_ne_zero
        (multigraphTensor_ne_zero F H_s (by decide))
    have hlog := Real.log_le_log (by linarith) hmono
    rw [Real.log_pow] at hlog
    dsimp [Real.logb]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
  obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ :=
    Finset.exists_mem_eq_inf' properCuts_nonempty (multigraphCutSize H_s)
  have hcut_S0 : multigraphCutSize H_s S₀ =
      ∑ p ∈ (upperPairs n).filter
        (fun p ↦ (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀)), mult p := by
    rw [multigraphCutSize_eq_card, Finset.card_eq_sum_ones, Finset.sum_filter,
      ← eEquiv.symm.sum_comp]
    have hsimp : ∀ x : E_s,
        (if (H_s.src (eEquiv.symm x) ∈ S₀ ∧ H_s.dst (eEquiv.symm x) ∉ S₀) ∨
            (H_s.src (eEquiv.symm x) ∉ S₀ ∧ H_s.dst (eEquiv.symm x) ∈ S₀) then 1 else 0) =
        if (x.1.1.1 ∈ S₀ ∧ x.1.1.2 ∉ S₀) ∨ (x.1.1.1 ∉ S₀ ∧ x.1.1.2 ∈ S₀) then 1 else 0 :=
      fun x ↦ by simp [H_s]
    simp_rw [hsimp]
    rw [Fintype.sum_sigma]
    have hinner : ∀ x : upperPairs n,
        (∑ _ : Fin (mult x.1),
          if (x.1.1 ∈ S₀ ∧ x.1.2 ∉ S₀) ∨ (x.1.1 ∉ S₀ ∧ x.1.2 ∈ S₀) then 1 else 0) =
        if (x.1.1 ∈ S₀ ∧ x.1.2 ∉ S₀) ∨ (x.1.1 ∉ S₀ ∧ x.1.2 ∈ S₀) then mult x.1 else 0 :=
      fun x ↦ by split_ifs <;> simp
    simp_rw [hinner]
    rw [Finset.sum_coe_sort (upperPairs n)
      (fun p ↦ if (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀) then mult p else 0),
      Finset.sum_filter]
  have hcut_diff : (s : ℝ) * cutWeight W S₀ - ((upperPairs n).card : ℝ) ≤
      (multigraphCutSize H_s S₀ : ℝ) := by
    rw [hcut_S0, Nat.cast_sum, cutWeight_eq_sum]
    set C_edges := (upperPairs n).filter
      (fun p ↦ (p.1 ∈ S₀ ∧ p.2 ∉ S₀) ∨ (p.1 ∉ S₀ ∧ p.2 ∈ S₀))
    have hcard_le : (C_edges.card : ℝ) ≤ ((upperPairs n).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hsum_ge : (s : ℝ) * (∑ p ∈ C_edges, W p.1 p.2) - (C_edges.card : ℝ) ≤
        ∑ p ∈ C_edges, (mult p : ℝ) := by
      rw [Finset.mul_sum, show (C_edges.card : ℝ) = ∑ _ ∈ C_edges, (1 : ℝ) by simp,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun p _ ↦ by
        dsimp [mult]; linarith [Nat.lt_floor_add_one ((s : ℝ) * W p.1 p.2)]
    linarith
  have hmin_le : minCut W ≤ cutWeight W S₀ := Finset.inf'_le (cutWeight W) hS₀_mem
  have h1 : (s : ℝ) * minCut W - ((upperPairs n).card : ℝ) ≤
      (s : ℝ) * Real.logb 2 (asymptoticSubrank T) := by
    have : (multigraphCutSize H_s S₀ : ℝ) = (multigraphMinCut H_s : ℝ) :=
      congrArg Nat.cast hS₀_eq.symm
    nlinarith
  have herr_lt : ((upperPairs n).card : ℝ) < (s : ℝ) * ε := by
    have hmul := mul_lt_mul_of_pos_right hs_gt hε
    field_simp at hmul; linarith
  nlinarith

end Papers.arxiv_2610_34273
