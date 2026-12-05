module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.Defs
public import Papers.arxiv_2606_23162.GeneratorsFSBounds
public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_23162.GeneratorsFSInit

/-!
# Correctness of Deterministic FS-Model Generator Discovery (`Lemma \ref{AlgGabelian21}`, FS Part)

Proves full deterministic correctness of `generatorsFSProg n` (defined and universally bounded in
`GeneratorsFSBounds.lean`) on every finite abelian group `(Fin n, op)` (`n ≥ 1`), establishing
the FS-model half of `Lemma \ref{AlgGabelian21}` (`main.tex:206-218`):

* outputs `t ≤ Nat.log 2 n` generators `a : Fin t → Fin n` in `arrGen`, orders `K : Fin t → ℕ`
  (`2 ≤ K i`, `∏ K i = n`) in `arrK`, and triangular relations `L : Fin t → Fin t → ℕ`
  (`j < i → L i j < K j`, `i ≤ j → L i j = 0`) in `arrL` (`RAMHasKL K L`),
* satisfies `a_i^{K i} = ∏_{j < i} a_j^{L i j}` and `Function.Bijective (evalHom ...)`, yielding
  the canonical isomorphism `evalEquiv : MonomialGroup K L hK ≃* OnGroup g`,
* runs in at most `3 * n` Cayley-table queries and `400 * n * (Nat.log 2 n + 3) + 600` RAM steps.

## Main results

* `generatorsFSProg_spec`: complete correctness, query bound, and `O(n log n)` RAM time bound of
  **Generators** on every finite abelian group (`Lemma \ref{AlgGabelian21}`, FS part).
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

private theorem ite_one_ne_zero {α : Sort*} (a b : α) :
    (if (1 : ℕ) ≠ 0 then a else b) = a := rfl

private theorem ite_zero_ne_zero {α : Sort*} (a b : α) :
    (if (0 : ℕ) ≠ 0 then a else b) = b := rfl

private theorem execDetFS_ite_fst_pos {n : ℕ} [NeZero n] {op : Fin n → Fin n → Fin n}
    {s : RAMState} {c : RAMExpr} {p q : RAMStmt} (h : c.eval s ≠ 0) :
    ((RAMStmt.ite c p q).execDetFS op s).1 = (p.execDetFS op s).1 := by
  rw [execDetFS_ite_fst]; split_ifs; rfl

/-! ### Phase 2 Step Correctness (`genFSStepProg`) -/

private theorem genFSStepProg_detFS_spec {n : ℕ} [NeZero n] (g : CommGroup (Fin n))
    (m : ℕ) (hmn : m < n) (s : RAMState) (hInv : GenFSInv g m s)
    (hX : s.regs regX = m) (hXL : s.regs regXLim = n) :
    let op : Fin n → Fin n → Fin n :=
      fun x y => (onGroupEquiv g) ((onGroupEquiv g).symm x * (onGroupEquiv g).symm y)
    let res := (genFSStepProg n).execDetFS op s
    res.1.regs regX = m ∧ res.1.regs regXLim = n ∧
    Nonempty (GenFSInv g (m + 1) (res.1.setReg regX (m + 1))) := by
  intro op
  set B := Nat.log 2 n + 1
  let eG := (onGroupEquiv g).symm
  let x : Fin n := ⟨m, hmn⟩
  rcases hInv with ⟨t, K, L, a, hK2, hLlt, hrel, hinj, hN, hB, hT, hM, hOk, hBudget, hGen, hKarr,
    hLFarr, hInH, hHList_lt, hHList_nodup, hHList_mem, hCoord, hCoordZero, hCovered⟩
  let hK : ∀ i, 0 < K i := fun i => by have := hK2 i; omega
  let φ : MonomialGroup K L hK →* OnGroup g := evalHom K L hK (fun i => eG (a i)) hrel
  set M := ∏ i : Fin t, K i
  have hMpos : 0 < M := Finset.prod_pos fun i _ => hK i
  have hMle : M ≤ n := prod_K_le_n_of_inj hinj
  by_cases hxH : ∃ u : MonomialGroup K L hK, φ u = eG x
  · have hin1 : s.arrs arrInH m = 1 := by
      have h := hInH x; simpa [x, φ, hxH, eG] using h
    have hcond0 : (RAMExpr.mul (.reg regOk) (.eq (.load arrInH (.reg regX)) (.const 0))).eval s = 0
        := by simp [hOk, hX, hin1]
    simp only [genFSStepProg_eq, execDetFS_ite, hcond0, ne_eq, not_true_eq_false, ↓reduceIte,
      execDetFS_skip]
    refine ⟨hX, hXL,
      ⟨{ t := t, K := K, L := L, a := a, hK2 := hK2, hLlt := hLlt, hrel := hrel, hinj := hinj,
         hN := by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hN,
         hB := by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hB,
         hT := by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hT,
         hM := by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hM,
         hOk := by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hOk,
         hBudget := by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hBudget,
         hGen := by simp only [RAMState.setReg_arrs]; exact hGen,
         hKarr := by simp only [RAMState.setReg_arrs]; exact hKarr,
         hLFarr := by simp only [RAMState.setReg_arrs]; exact hLFarr,
         hInH := by simp only [RAMState.setReg_arrs]; exact hInH,
         hHList_lt := by simp only [RAMState.setReg_arrs]; exact hHList_lt,
         hHList_nodup := by simp only [RAMState.setReg_arrs]; exact hHList_nodup,
         hHList_mem := by simp only [RAMState.setReg_arrs]; exact hHList_mem,
         hCoord := by simp only [RAMState.setReg_arrs]; exact hCoord,
         hCoordZero := by simp only [RAMState.setReg_arrs]; exact hCoordZero,
         hCovered := fun y hy => by
           by_cases hym : y.val = m
           · have hye : y = x := Fin.ext hym; rw [hye]; exact hxH
           · exact hCovered y (by omega) }⟩⟩
  · have hin0 : s.arrs arrInH m = 0 := by
      have h := hInH x; simpa [x, φ, hxH, eG] using h
    let H : Subgroup (OnGroup g) := φ.range
    have hx_not_H : eG x ∉ H := fun h => hxH h
    let qx : OnGroup g ⧸ H := QuotientGroup.mk (eG x)
    set k := orderOf qx with hk_def
    have hk_pos : 0 < k := orderOf_pos qx
    have hqx_ne1 : qx ≠ 1 := by
      intro h1; exact hx_not_H ((QuotientGroup.eq_one_iff (eG x)).mp h1)
    have hk_ge2 : 2 ≤ k := by
      have hne1 : k ≠ 1 := fun h1 => hqx_ne1 (by simpa [← hk_def, h1] using pow_orderOf_eq_one qx)
      omega
    have hpow_not_H : ∀ r : ℕ, 1 ≤ r → r < k → (eG x) ^ r ∉ H := by
      intro r hr1 hrk hmem
      have hq1 : qx ^ r = 1 := by
        rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hmem
      have hdvd : k ∣ r := orderOf_dvd_of_pow_eq_one hq1
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le.mpr hrk)
    have hpow_k_H : (eG x) ^ k ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact pow_orderOf_eq_one qx
    obtain ⟨u_k, hu_k⟩ := hpow_k_H
    let K' : Fin (t + 1) → ℕ := Fin.snoc K k
    have hK'2 : ∀ i : Fin (t + 1), 2 ≤ K' i := by
      intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [K'] using hk_ge2
      · simpa [K'] using hK2 j
    let hK' : ∀ i : Fin (t + 1), 0 < K' i := fun i => by have := hK'2 i; omega
    let L' : Fin (t + 1) → Fin (t + 1) → ℕ := fun i j =>
      if hi : i.val < t then
        if hj : j.val < t then L ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < t then (u_k.exp ⟨j.val, hj⟩).val else 0
    let a' : Fin (t + 1) → Fin n := Fin.snoc a x
    have hL'lt : ∀ i j : Fin (t + 1), j < i → L' i j < K' j := by
      intro i j hji
      have hjt : j.val < t := by omega
      have hKj : K' j = K ⟨j.val, hjt⟩ := by
        convert Fin.snoc_castSucc (α := fun _ => ℕ) k K ⟨j.val, hjt⟩; exact Fin.ext rfl
      rw [hKj]; dsimp only [L']; split_ifs with hi
      · exact hLlt ⟨i.val, hi⟩ ⟨j.val, hjt⟩ hji
      · exact (u_k.exp ⟨j.val, hjt⟩).isLt
    have hrel' : ∀ i : Fin (t + 1),
        (eG (a' i)) ^ K' i =
          ∏ j ∈ Finset.univ.filter (fun j : Fin (t + 1) => j < i), (eG (a' j)) ^ L' i j := by
      intro i
      refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · simp only [a', K', Fin.snoc_last]
        have hfilt : Finset.univ.filter (fun j : Fin (t + 1) => j < Fin.last t) =
            Finset.univ.image Fin.castSucc := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
          · rintro ⟨j₀, rfl⟩; exact j₀.isLt
        rw [hfilt, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
        have hcongr : ∏ j₀ : Fin t, (eG (a' j₀.castSucc)) ^ L' (Fin.last t) j₀.castSucc =
            ∏ j₀ : Fin t, (eG (a j₀)) ^ (u_k.exp j₀).val := by
          refine Finset.prod_congr rfl fun j₀ _ => ?_
          simp [a', L', j₀.isLt]
        rw [hcongr, ← evalHom_apply K L hK (fun i => eG (a i)) hrel u_k]
        exact hu_k.symm
      · simp only [a', K', Fin.snoc_castSucc]
        have hfilt : Finset.univ.filter (fun j : Fin (t + 1) => j < i₀.castSucc) =
            (Finset.univ.filter (fun j₀ : Fin t => j₀ < i₀)).image Fin.castSucc := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj; exact ⟨⟨j.val, lt_trans hj i₀.isLt⟩, hj, rfl⟩
          · rintro ⟨j₀, hj₀, rfl⟩; exact hj₀
        rw [hfilt, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
        rw [hrel i₀]
        refine Finset.prod_congr rfl fun j₀ _ => ?_
        simp [L', i₀.isLt, j₀.isLt, eG]
    let φ' : MonomialGroup K' L' hK' →* OnGroup g :=
      evalHom K' L' hK' (fun i => eG (a' i)) hrel'
    let splitInit (u : MonomialGroup K' L' hK') : MonomialGroup K L hK :=
      ⟨fun j => ⟨(u.exp j.castSucc).val, by simpa [K'] using (u.exp j.castSucc).isLt⟩⟩
    have hφ'_split : ∀ u : MonomialGroup K' L' hK',
        φ' u = φ (splitInit u) * (eG x) ^ (u.exp (Fin.last t)).val := by
      intro u
      rw [evalHom_apply, Fin.prod_univ_castSucc, evalHom_apply]
      simp [splitInit, a']
    let mkExt (u : MonomialGroup K L hK) (r : ℕ) (hr : r < k) : MonomialGroup K' L' hK' :=
      ⟨Fin.snoc (fun j => ⟨(u.exp j).val, by simp [K']⟩)
        ⟨r, by simp [K', hr]⟩⟩
    have hφ'_mkExt : ∀ (u : MonomialGroup K L hK) (r : ℕ) (hr : r < k),
        φ' (mkExt u r hr) = φ u * (eG x) ^ r := by
      intro u r hr
      rw [hφ'_split]
      have hinit : splitInit (mkExt u r hr) = u := by
        ext j; simp [splitInit, mkExt]
      simp [hinit, mkExt]
    have hinj' : Function.Injective φ' := by
      rw [injective_iff_map_eq_one]
      intro u hu
      rw [hφ'_split] at hu
      set r := (u.exp (Fin.last t)).val
      have hrk : r < k := by simpa [K'] using (u.exp (Fin.last t)).isLt
      have hxr_H : (eG x) ^ r ∈ H := by
        refine ⟨(splitInit u)⁻¹, ?_⟩
        rw [map_inv]; exact (eq_inv_of_mul_eq_one_right hu).symm
      have hr0 : r = 0 := by
        by_contra hne; exact hpow_not_H r (by omega) hrk hxr_H
      have hφ1 : φ (splitInit u) = 1 := by simpa [r, hr0] using hu
      have hinit1 := hinj (hφ1.trans (map_one φ).symm)
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change r = ((1 : MonomialGroup K' L' hK').exp (Fin.last t)).val
        rw [monomialGroup_one_exp]; exact hr0
      · have hj := congrArg (fun z : MonomialGroup K L hK => (z.exp j).val) hinit1
        rw [monomialGroup_one_exp] at hj
        rw [monomialGroup_one_exp]
        simpa [splitInit] using hj
    have hprod' : ∏ i : Fin (t + 1), K' i = M * k := by
      rw [Fin.prod_univ_castSucc]; simp [K', M]
    have hMk_le : M * k ≤ n := by rw [← hprod']; exact prod_K_le_n_of_inj hinj'
    have hk_le_n : k ≤ n := le_trans (Nat.le_mul_of_pos_left k hMpos) hMk_le
    have ht_lt_B : t < B := by
      have h2t : 2 ^ (t + 1) ≤ n := le_trans (pow_two_le_prod_K hK'2) (by rw [hprod']; exact hMk_le)
      have hlog : t + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) h2t
      omega
    have hbud_ge : k - 1 + (k - 1) * M < s.regs regBudget := by
      have h1 : (k - 1) * M + M = M * k := by
        have : k - 1 + 1 = k := by omega
        calc (k - 1) * M + M = (k - 1 + 1) * M := by ring
          _ = M * k := by rw [this, mul_comm]
      have h2 : k - 1 ≤ (k - 1) * M := Nat.le_mul_of_pos_right _ hMpos
      have h3 : 2 * n ≤ s.regs regBudget + 2 * (M - 1) := hBudget
      omega
    have hHList_surj : ∀ u : MonomialGroup K L hK,
        ∃ idx, ∃ hidx : idx < M,
          (⟨s.arrs arrHList idx, hHList_lt idx hidx⟩ : Fin n) = eG.symm (φ u) := by
      let f : Fin M → MonomialGroup K L hK := fun idx =>
        (hHList_mem idx.val idx.isLt).choose
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ hEq
        have h1 : φ (f i₁) = eG ⟨s.arrs arrHList i₁.val, hHList_lt i₁.val i₁.isLt⟩ :=
          (hHList_mem i₁.val i₁.isLt).choose_spec
        have h2 : φ (f i₂) = eG ⟨s.arrs arrHList i₂.val, hHList_lt i₂.val i₂.isLt⟩ :=
          (hHList_mem i₂.val i₂.isLt).choose_spec
        rw [hEq] at h1
        have hval : s.arrs arrHList i₁.val = s.arrs arrHList i₂.val :=
          congrArg Fin.val (eG.injective (h1.symm.trans h2))
        exact Fin.ext (hHList_nodup i₁.val i₂.val i₁.isLt i₂.isLt hval)
      have hf_surj : Function.Surjective f :=
        ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hf_inj, by rw [Fintype.card_fin, card_monomialGroup]⟩).2
      intro u
      obtain ⟨idx, hidx⟩ := hf_surj u
      refine ⟨idx.val, idx.isLt, ?_⟩
      have hspec : φ (f idx) = eG ⟨s.arrs arrHList idx.val, hHList_lt idx.val idx.isLt⟩ :=
        (hHList_mem idx.val idx.isLt).choose_spec
      rw [hidx] at hspec
      exact eG.injective (by simpa [eG] using hspec.symm)
    -- Step 2a: trace order-finding loop via `genFSOrderLoop_spec`
    set s0 := (((s.setReg regCur m).setReg regK 1).setReg regHit 0).setArr arrPow 1 m
    set sW := (RAMStmt.execDetFSLoop (fun st => genFSOrderBody.execDetFS op st)
      (.mul (.reg regOk) (.eq (.reg regHit) (.const 0))) n s0).1
    have hOrdAll : sW.regs regT = t ∧ sW.regs regN = n ∧ sW.regs regB = Nat.log 2 n + 1 ∧
        sW.regs regM = ∏ i : Fin t, K i ∧ sW.regs regOk = 1 ∧ sW.regs regX = m ∧
        sW.regs regXLim = n ∧ sW.regs regBudget + (k - 1) = s.regs regBudget ∧
        sW.regs regK = k ∧ sW.regs regCur = (eG.symm ((eG x) ^ k)).val ∧ sW.regs regHit = 1 ∧
        (∀ r, 1 ≤ r → r < k → sW.arrs arrPow r = (eG.symm ((eG x) ^ r)).val) ∧
        (∀ ar, ar ≠ arrPow → sW.arrs ar = s.arrs ar) :=
      genFSOrderLoop_spec g m hmn s hK2 hrel hN hB hT hM hOk hX hXL hInH
        k hk_ge2 hk_le_n (by omega) hpow_not_H u_k hu_k
    rcases hOrdAll with ⟨hW_T, hW_N, hW_B, hW_M, hW_Ok, hW_X, hW_XL, hW_Bud, hW_K, hW_Cur, hW_Hit,
      hW_Pow, hW_Arr⟩
    -- Step 2b: store `arrGen[t]`, `arrK[t]`, copy `arrLFlat[t * B + j]`
    set sLF0 := (sW.setArr arrGen t m).setArr arrK t k
    let cpLF := forUpProg regJ regJLim (.reg regT)
      (.store arrLFlat (.add (.mul (.reg regT) (.const B)) (.reg regJ))
        (.load arrCoord (.add (.mul (.reg regCur) (.const B)) (.reg regJ))))
    let InvLF (jlim : ℕ) (u : RAMState) : Prop :=
      (∀ r, r ≠ regJ → r ≠ regJLim → u.regs r = sLF0.regs r) ∧
      (∀ a, a ≠ arrLFlat → u.arrs a = sLF0.arrs a) ∧
      (∀ i j : Fin t, j < i → u.arrs arrLFlat (i.val * B + j.val) = L i j) ∧
      (∀ j : Fin t, j.val < jlim → u.arrs arrLFlat (t * B + j.val) = (u_k.exp j).val)
    have hLFSpec := forUpProg_spec (by decide : regJ ≠ regJLim) (.reg regT)
      (.store arrLFlat (.add (.mul (.reg regT) (.const B)) (.reg regJ))
        (.load arrCoord (.add (.mul (.reg regCur) (.const B)) (.reg regJ)))) sLF0 InvLF 15
      ⟨fun r h1 h2 => by simp [h1, h2], fun _ _ => by simp,
       fun i j hji => by
         simp only [RAMState.setReg_arrs, sLF0,
           RAMState.setArr_arrs_ne_arr _ (by decide : arrLFlat ≠ arrK),
           RAMState.setArr_arrs_ne_arr _ (by decide : arrLFlat ≠ arrGen),
           hW_Arr arrLFlat (by decide)]
         exact hLFarr i j hji,
       fun _ h => absurd h (Nat.not_lt_zero _)⟩
      (fun j u hjlt hJ hJL ⟨hreg, harr, hold, hnew⟩ => by
        have hjt : j < t := by simpa [sLF0, hW_T] using hjlt
        have huT : u.regs regT = t := by
          rw [hreg regT (by decide) (by decide)]; simp [sLF0, hW_T]
        have huCur : u.regs regCur = (eG.symm ((eG x) ^ k)).val := by
          rw [hreg regCur (by decide) (by decide)]; simp [sLF0, hW_Cur]
        have huCoord : u.arrs arrCoord ((eG.symm ((eG x) ^ k)).val * B + j) =
            (u_k.exp ⟨j, hjt⟩).val := by
          rw [harr arrCoord (by decide)]
          simp only [sLF0, RAMState.setArr_arrs_ne_arr _ (by decide : arrCoord ≠ arrK),
            RAMState.setArr_arrs_ne_arr _ (by decide : arrCoord ≠ arrGen),
            hW_Arr arrCoord (by decide)]
          exact hCoord (eG.symm ((eG x) ^ k)) u_k (by simpa [eG] using hu_k) ⟨j, hjt⟩
        refine ⟨by simp [hJ], by simp [hJL],
          ⟨fun r h1 h2 => by simp [h1, hreg r h1 h2],
           fun a ha => by
             ext idx; simp [RAMState.setArr_arrs_ne_arr _ ha, harr a ha],
           fun i' j' hji' => by
             simp only [RAMStmt.execPure_store, RAMExpr.eval_const, RAMExpr.eval_reg,
               RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul, huT, hJ,
               RAMState.setReg_arrs]
             have hne := mul_add_ne_of_ne_lt (by omega : i'.val ≠ t)
               (by omega : j'.val < B) (by omega : j < B)
             rw [RAMState.setArr_arrs_ne_idx _ _ hne]; exact hold i' j' hji',
           fun j' hj' => by
             simp only [RAMStmt.execPure_store, RAMExpr.eval_const, RAMExpr.eval_reg,
               RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul, huT, huCur, hJ, huCoord,
               RAMState.setReg_arrs]
             by_cases hjEq : j'.val = j
             · have hfin : j' = ⟨j, hjt⟩ := Fin.ext hjEq
               rw [hjEq, RAMState.setArr_arrs_same, hfin]
             · rw [RAMState.setArr_arrs_ne_idx _ _ (by omega)]; exact hnew j' (by omega)⟩,
          by simp⟩)
    set sLF := (cpLF.execPure sLF0).1
    have hLF_inv : InvLF t sLF := by
      simpa [sLF, cpLF, sLF0, hW_T] using hLFSpec.2.2.1
    -- Step 2c: coset-expansion double loop (`r = 1..k-1`, `hIdx = 0..M-1`)
    let Covered (r hIdx : ℕ) (v : MonomialGroup K' L' hK') : Prop :=
      (v.exp (Fin.last t)).val < r ∨
      ((v.exp (Fin.last t)).val = r ∧
        ∃ hi, ∃ hhi : hi < hIdx, ∃ hhiM : hi < M,
          eG ⟨s.arrs arrHList hi, hHList_lt hi hhiM⟩ * (eG x) ^ r = φ' v)
    let CosetCore (r hIdx : ℕ) (u : RAMState) : Prop :=
      u.regs regT = t ∧ u.regs regN = n ∧ u.regs regB = B ∧ u.regs regOk = 1 ∧
      u.regs regX = m ∧ u.regs regXLim = n ∧ u.regs regK = k ∧ u.regs regOldM = M ∧
      u.regs regPowIdx = r ∧
      u.regs regM = r * M + hIdx ∧
      u.regs regBudget + (k - 1) + ((r - 1) * M + hIdx) = s.regs regBudget ∧
      (∀ i : Fin (t + 1), u.arrs arrGen i.val = (a' i).val) ∧
      (∀ i : Fin (t + 1), u.arrs arrK i.val = K' i) ∧
      (∀ i j : Fin (t + 1), j < i → u.arrs arrLFlat (i.val * B + j.val) = L' i j) ∧
      (∀ d, 1 ≤ d → d < k → u.arrs arrPow d = (eG.symm ((eG x) ^ d)).val) ∧
      (∀ idx < M, u.arrs arrHList idx = s.arrs arrHList idx) ∧
      (∀ idx < r * M + hIdx,
        ∃ hlt : u.arrs arrHList idx < n,
          ∃ v : MonomialGroup K' L' hK',
            φ' v = eG ⟨u.arrs arrHList idx, hlt⟩ ∧ Covered r hIdx v) ∧
      (∀ idx₁ idx₂, idx₁ < r * M + hIdx → idx₂ < r * M + hIdx →
        u.arrs arrHList idx₁ = u.arrs arrHList idx₂ → idx₁ = idx₂) ∧
      (∀ y : Fin n,
        u.arrs arrInH y.val =
          if ∃ v : MonomialGroup K' L' hK', φ' v = eG y ∧ Covered r hIdx v then 1 else 0) ∧
      (∀ (y : Fin n) (v : MonomialGroup K' L' hK'), φ' v = eG y → Covered r hIdx v →
        (∀ j : Fin (t + 1), u.arrs arrCoord (y.val * B + j.val) = (v.exp j).val) ∧
        (∀ j, t + 1 ≤ j → j < B → u.arrs arrCoord (y.val * B + j) = 0))
    set sR0 := (sLF.setReg regOldM M).setReg regPowIdx 1
    have hCoset0 : CosetCore 1 0 sR0 := by
      have hregLF := hLF_inv.1
      have harrLF := hLF_inv.2.1
      have hLF_arr : ∀ a, a ≠ arrLFlat → a ≠ arrK → a ≠ arrGen → a ≠ arrPow →
          sR0.arrs a = s.arrs a := fun a ha1 ha2 ha3 ha4 => by
        simp only [sR0, RAMState.setReg_arrs, harrLF a ha1, sLF0]
        ext idx
        simp only [RAMState.setArr_arrs_ne_arr _ ha2, RAMState.setArr_arrs_ne_arr _ ha3]
        rw [hW_Arr a ha4]
      have hCov10 : ∀ v : MonomialGroup K' L' hK', Covered 1 0 v ↔
        (v.exp (Fin.last t)).val = 0 := by
        intro v; simp [Covered]
      have hEx10 : ∀ y : Fin n,
          (∃ v : MonomialGroup K' L' hK', φ' v = eG y ∧ Covered 1 0 v) ↔
          (∃ u : MonomialGroup K L hK, φ u = eG y) := by
        intro y; constructor
        · rintro ⟨v, hv, hcv⟩
          have hv0 : (v.exp (Fin.last t)).val = 0 := (hCov10 v).mp hcv
          exact ⟨splitInit v, by rw [hφ'_split, hv0, pow_zero, mul_one] at hv; exact hv⟩
        · rintro ⟨u, hu⟩
          refine ⟨mkExt u 0 hk_pos, by rw [hφ'_mkExt u 0 hk_pos]; simpa using hu,
            (hCov10 _).mpr (by simp [mkExt])⟩
      have hR0 : ∀ r, r ≠ regOldM → r ≠ regPowIdx → r ≠ regJ → r ≠ regJLim →
          sR0.regs r = sW.regs r := fun r h1 h2 h3 h4 => by
        simp only [sR0, RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h1]
        rw [hregLF r h3 h4]; simp [sLF0]
      refine ⟨by rw [hR0 regT (by decide) (by decide) (by decide) (by decide), hW_T],
        by rw [hR0 regN (by decide) (by decide) (by decide) (by decide), hW_N],
        by rw [hR0 regB (by decide) (by decide) (by decide) (by decide), hW_B],
        by rw [hR0 regOk (by decide) (by decide) (by decide) (by decide), hW_Ok],
        by rw [hR0 regX (by decide) (by decide) (by decide) (by decide), hW_X],
        by rw [hR0 regXLim (by decide) (by decide) (by decide) (by decide), hW_XL],
        by rw [hR0 regK (by decide) (by decide) (by decide) (by decide), hW_K],
        by simp [sR0], by simp [sR0],
        by rw [hR0 regM (by decide) (by decide) (by decide) (by decide), hW_M]; simp [M],
        by rw [hR0 regBudget (by decide) (by decide) (by decide) (by decide)]
           simpa using hW_Bud,
        fun i => by
          simp only [sR0, RAMState.setReg_arrs, harrLF arrGen (by decide), sLF0,
            RAMState.setArr_arrs_ne_arr _ (by decide : arrGen ≠ arrK)]
          refine Fin.lastCases (by simp [a', x]) (fun j => ?_) i
          simp only [a', Fin.snoc_castSucc, Fin.val_castSucc]
          rw [RAMState.setArr_arrs_ne_idx _ _ (by omega), hW_Arr arrGen (by decide)]; exact hGen j,
        fun i => by
          simp only [sR0, RAMState.setReg_arrs, harrLF arrK (by decide), sLF0]
          refine Fin.lastCases (by simp [K']) (fun j => ?_) i
          simp only [K', Fin.snoc_castSucc, Fin.val_castSucc]
          rw [RAMState.setArr_arrs_ne_idx _ _ (by omega),
            RAMState.setArr_arrs_ne_arr _ (by decide : arrK ≠ arrGen),
            hW_Arr arrK (by decide)]; exact hKarr j,
        fun i j hji => by
          simp only [sR0, RAMState.setReg_arrs]; have hjt : j.val < t := by omega
          revert hji; refine Fin.lastCases (fun _ => ?_) (fun i₀ hji => ?_) i
          · dsimp only [L']; simp only [lt_irrefl, ↓reduceDIte, hjt, Fin.val_last]
            exact hLF_inv.2.2.2 ⟨j.val, hjt⟩ hjt
          · dsimp only [L']; simp only [i₀.isLt, hjt, ↓reduceDIte, Fin.val_castSucc]
            exact hLF_inv.2.2.1 i₀ ⟨j.val, hjt⟩ (show (⟨j.val, hjt⟩ : Fin t).val < i₀.val from hji),
        fun d hd1 hdk => by
          simp only [sR0, RAMState.setReg_arrs, harrLF arrPow (by decide), sLF0,
            RAMState.setArr_arrs_ne_arr _ (by decide : arrPow ≠ arrK),
            RAMState.setArr_arrs_ne_arr _ (by decide : arrPow ≠ arrGen)]; exact hW_Pow d hd1 hdk,
        fun idx hidx => by rw [hLF_arr arrHList (by decide) (by decide) (by decide) (by decide)],
        fun idx hidx => by
          have hidxM : idx < M := by omega
          rw [hLF_arr arrHList (by decide) (by decide) (by decide) (by decide)]
          obtain ⟨u, hu⟩ := hHList_mem idx hidxM
          refine ⟨hHList_lt idx hidxM, mkExt u 0 hk_pos, ?_, (hCov10 _).mpr (by simp [mkExt])⟩
          rw [hφ'_mkExt u 0 hk_pos]; simpa using hu,
        fun i₁ i₂ h1 h2 => by
          rw [hLF_arr arrHList (by decide) (by decide) (by decide) (by decide)]
          exact hHList_nodup i₁ i₂ (by omega) (by omega),
        fun y => by
          rw [hLF_arr arrInH (by decide) (by decide) (by decide) (by decide), hInH y]
          simp only [hEx10 y, φ, eG],
        fun y v hv hcv => by
          rw [hLF_arr arrCoord (by decide) (by decide) (by decide) (by decide)]
          have hv0 : (v.exp (Fin.last t)).val = 0 := (hCov10 v).mp hcv
          have hu : φ (splitInit v) = eG y := by
            rw [hφ'_split, hv0, pow_zero, mul_one] at hv; exact hv
          refine ⟨fun j => ?_, fun j hj1 hjB => hCoordZero y (splitInit v) hu j (by omega) hjB⟩
          refine Fin.lastCases ?_ (fun j₀ => hCoord y (splitInit v) hu j₀) j
          rw [Fin.val_last, hv0]; exact hCoordZero y (splitInit v) hu t le_rfl ht_lt_B⟩
    -- Inner loop invariant: advances `(r, hIdx) → (r, M)`
    have hInnerLoop : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrk : r < k) (rem hIdx : ℕ) (u : RAMState),
        hIdx ≤ M → M - hIdx ≤ rem → u.regs regHIdx = hIdx → CosetCore r hIdx u →
        CosetCore r M
          (RAMStmt.execDetFSLoop (fun st => (genFSCosetInnerBody n).execDetFS op st)
            (.mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM))) rem u).1 := by
      intro r hr1 hrk rem
      induction rem with
      | zero =>
        intro hIdx u hle hrem _ hC
        have heq : hIdx = M := by omega
        subst heq; exact hC
      | succ rem ih =>
        intro hIdx u hle hrem hHIdx hC
        by_cases hdone : hIdx = M
        · subst hdone
          have hc0 : (RAMExpr.mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM))).eval u = 0 := by
            simp [hHIdx, hC.2.2.2.2.2.2.2.1]
          simpa [execDetFSLoop_zero, execDetFSLoop_succ, hc0] using hC
        · have hltM : hIdx < M := by omega
          have hcond : (RAMExpr.mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM))).eval u ≠
            0 := by
            simp [hC.2.2.2.1, hHIdx, hC.2.2.2.2.2.2.2.1, hltM]
          have hbud_pos : 0 < u.regs regBudget := by
            have h1 := hC.2.2.2.2.2.2.2.2.2.2.1
            have h2 : (r - 1) * M + hIdx < (k - 1) * M := by
              have hrm : (r - 1 + 1) * M ≤ (k - 1) * M := Nat.mul_le_mul_right M (by omega)
              rw [add_mul, one_mul] at hrm; omega
            omega
          have hh_eq : u.arrs arrHList hIdx = s.arrs arrHList hIdx :=
            hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hIdx hltM
          have hh_lt : s.arrs arrHList hIdx < n := hHList_lt hIdx hltM
          let hElem : Fin n := ⟨s.arrs arrHList hIdx, hh_lt⟩
          obtain ⟨u_h, hu_h⟩ := hHList_mem hIdx hltM
          have hp_eq : u.arrs arrPow r = (eG.symm ((eG x) ^ r)).val :=
            hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r hr1 hrk
          let v_new : MonomialGroup K' L' hK' := mkExt u_h r hrk
          let zElem : Fin n := eG.symm (φ' v_new)
          have hop_z : op ⟨u.arrs arrHList hIdx % n, Nat.mod_lt _ (NeZero.pos n)⟩
              ⟨u.arrs arrPow r % n, Nat.mod_lt _ (NeZero.pos n)⟩ = zElem := by
            have h1 : (⟨u.arrs arrHList hIdx % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) =
              hElem := by
              apply Fin.ext; dsimp only; rw [hh_eq, Nat.mod_eq_of_lt hh_lt]
            have h2 : (⟨u.arrs arrPow r % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) =
                eG.symm ((eG x) ^ r) := by
              apply Fin.ext; dsimp only; rw [hp_eq, Nat.mod_eq_of_lt (eG.symm ((eG x) ^ r)).isLt]
            rw [h1, h2]
            dsimp only [op, zElem, v_new]
            rw [hφ'_mkExt u_h r hrk, hu_h]
            simp [eG, hElem]
          have hnotCov : ¬ Covered r hIdx v_new := by
            rintro (hlt_r | ⟨_, hi, hhi, hhiM, hEq⟩)
            · simp [v_new, mkExt] at hlt_r
            · dsimp only [v_new] at hEq
              rw [hφ'_mkExt u_h r hrk, hu_h] at hEq
              have hEq' : eG ⟨s.arrs arrHList hi, hHList_lt hi hhiM⟩ = eG hElem :=
                mul_right_cancel hEq
              have hval : s.arrs arrHList hi = s.arrs arrHList hIdx :=
                congrArg Fin.val (eG.injective hEq')
              exact absurd (hHList_nodup hi hIdx hhiM hltM hval) (by omega)
          have hInH_z0 : u.arrs arrInH zElem.val = 0 := by
            rw [hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 zElem]
            have hnot : ¬ ∃ v : MonomialGroup K' L' hK', φ' v = eG zElem ∧ Covered r hIdx v := by
              rintro ⟨v, hv, hcv⟩
              have hv_eq : v = v_new := hinj' (by simpa [zElem, eG] using hv)
              exact hnotCov (hv_eq ▸ hcv)
            simp [hnot]
          have hM_lt_n : r * M + hIdx < n := by
            have h1 : (r + 1) * M ≤ k * M := Nat.mul_le_mul_right M (by omega)
            rw [add_mul, one_mul] at h1; rw [mul_comm] at hMk_le; omega
          -- Evaluate `genFSCosetInnerBody n` on `u`
          set u2 := (u.setReg regBudget (u.regs regBudget - 1)).setReg regZ zElem.val
          set u3 := (u2.setArr arrInH zElem.val 1).setArr arrHList (r * M + hIdx) zElem.val
          let cpC := forUpProg regJ regJLim (.const B)
            (.store arrCoord (.add (.mul (.reg regZ) (.const B)) (.reg regJ))
              (.load arrCoord
                (.add (.mul (.load arrHList (.reg regHIdx)) (.const B)) (.reg regJ))))
          have hz_ne_h : zElem ≠ hElem := by
            intro hEq
            have h1 : (eG x) ^ r = 1 := by
              have h2 := congrArg eG hEq
              dsimp only [zElem, v_new] at h2
              rw [Equiv.apply_symm_apply, hφ'_mkExt u_h r hrk, hu_h] at h2
              change eG hElem * (eG x) ^ r = eG hElem at h2
              exact mul_left_cancel (a := eG hElem) (by simpa using h2)
            exact hpow_not_H r hr1 hrk (by rw [h1]; exact H.one_mem)
          have hz_val_ne_h : zElem.val ≠ hElem.val := fun h => hz_ne_h (Fin.ext h)
          let InvC (jlim : ℕ) (w : RAMState) : Prop :=
            (∀ reg, reg ≠ regJ → reg ≠ regJLim → w.regs reg = u3.regs reg) ∧
            (∀ a, a ≠ arrCoord → w.arrs a = u3.arrs a) ∧
            (∀ y : Fin n, y ≠ zElem → ∀ j < B, w.arrs arrCoord (y.val * B + j) =
              u.arrs arrCoord (y.val * B + j)) ∧
            (∀ j < jlim, w.arrs arrCoord (zElem.val * B + j) =
              u.arrs arrCoord (hElem.val * B + j))
          have hCpS := forUpProg_spec (by decide : regJ ≠ regJLim) (.const B)
            (.store arrCoord (.add (.mul (.reg regZ) (.const B)) (.reg regJ))
              (.load arrCoord
                (.add (.mul (.load arrHList (.reg regHIdx)) (.const B)) (.reg regJ))))
            u3 InvC 20
            ⟨fun reg h1 h2 => by simp [h1, h2], fun _ _ => by simp,
             fun y _ j _ => by
               simp only [RAMState.setReg_arrs, u3, u2,
                 RAMState.setArr_arrs_ne_arr _ (by decide : arrCoord ≠ arrHList),
                 RAMState.setArr_arrs_ne_arr _ (by decide : arrCoord ≠ arrInH)],
             fun _ h => absurd h (Nat.not_lt_zero _)⟩
            (fun j w hjlt hJ hJL ⟨hwreg, hwarr, hwold, hwnew⟩ => by
              have hjB : j < B := by simpa using hjlt
              have hwZ : w.regs regZ = zElem.val := by
                rw [hwreg regZ (by decide) (by decide)]; simp [u3, u2]
              have hwHI : w.regs regHIdx = hIdx := by
                rw [hwreg regHIdx (by decide) (by decide)]; simp [u3, u2, hHIdx]
              have hwHL : w.arrs arrHList hIdx = hElem.val := by
                rw [hwarr arrHList (by decide)]
                have hne : hIdx ≠ r * M + hIdx := by
                  have := Nat.mul_pos (by omega : 0 < r) hMpos; omega
                simp only [u3, RAMState.setArr_arrs_ne_idx _ _ hne,
                  RAMState.setArr_arrs_ne_arr _ (by decide : arrHList ≠ arrInH), u2,
                  RAMState.setReg_arrs, hh_eq, hElem]
              have hwSrc : w.arrs arrCoord (hElem.val * B + j) =
                  u.arrs arrCoord (hElem.val * B + j) := hwold hElem hz_ne_h.symm j hjB
              refine ⟨by simp [hJ], by simp [hJL],
                ⟨fun reg h1 h2 => by simp [h1, hwreg reg h1 h2],
                 fun a ha => by
                   ext idx; simp [RAMState.setArr_arrs_ne_arr _ ha, hwarr a ha],
                 fun y hy j' hj' => by
                   simp only [RAMStmt.execPure_store, RAMExpr.eval_const, RAMExpr.eval_reg,
                     RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul, hwZ, hJ,
                     RAMState.setReg_arrs]
                   have hne := mul_add_ne_of_ne_lt (fun h => hy (Fin.ext h)) hj' hjB
                   rw [RAMState.setArr_arrs_ne_idx _ _ hne]; exact hwold y hy j' hj',
                 fun j' hj' => by
                   simp only [RAMStmt.execPure_store, RAMExpr.eval_const, RAMExpr.eval_reg,
                     RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul, hwZ, hwHI, hwHL, hJ,
                     hwSrc, RAMState.setReg_arrs]
                   by_cases hjeq : j' = j
                   · subst hjeq; simp
                   · rw [RAMState.setArr_arrs_ne_idx _ _ (by omega)]; exact hwnew j' (by omega)⟩,
                by simp⟩)
          set u4 := (cpC.execPure u3).1
          have hu4 : InvC B u4 := by simpa [u4, cpC] using hCpS.2.2.1
          set uNext := ((u4.setArr arrCoord (zElem.val * B + t) r).setReg regM
            (r * M + hIdx + 1)).setReg regHIdx (hIdx + 1)
          have hbody_eq : ((genFSCosetInnerBody n).execDetFS op u).1 = uNext := by
            have hu2_Z : u2.regs regZ = zElem.val := by simp [u2]
            have hu2_M : u2.regs regM = r * M + hIdx := by simp [u2, hC.2.2.2.2.2.2.2.2.2.1]
            have hu2_inH : u2.arrs arrInH zElem.val = 0 := by simp [u2, hInH_z0]
            have hT4 : u4.regs regT = t := by
              rw [hu4.1 regT (by decide) (by decide)]; simp [u3, u2, hC.1]
            have hZ4 : u4.regs regZ = zElem.val := by
              rw [hu4.1 regZ (by decide) (by decide)]; simp [u3, u2]
            have hP4 : u4.regs regPowIdx = r := by
              rw [hu4.1 regPowIdx (by decide) (by decide)]; simp [u3, u2, hC.2.2.2.2.2.2.2.2.1]
            have hM4 : u4.regs regM = r * M + hIdx := by
              rw [hu4.1 regM (by decide) (by decide)]; simp [u3, u2, hC.2.2.2.2.2.2.2.2.2.1]
            have hHI4 : u4.regs regHIdx = hIdx := by
              rw [hu4.1 regHIdx (by decide) (by decide)]; simp [u3, u2, hHIdx]
            have hcp_eq : ((forUpProg regJ regJLim (.const (Nat.log 2 n + 1))
                (.store arrCoord (.add (.mul (.reg regZ) (.const (Nat.log 2 n + 1))) (.reg regJ))
                  (.load arrCoord
                    (.add (.mul (.load arrHList (.reg regHIdx)) (.const (Nat.log 2 n + 1)))
                      (.reg regJ))))).execDetFS op u3).1 = u4 :=
              execDetFS_pure_fst op (forUpProg_isPure trivial : cpC.IsPure) u3
            have hcond1 : (RAMExpr.lt (.const 0) (.reg regBudget)).eval u ≠ 0 := by
              simp [hbud_pos]
            have hcond2 : (RAMExpr.mul (.eq (.load arrInH (.reg regZ)) (.const 0))
                (.lt (.reg regM) (.const n))).eval u2 ≠ 0 := by
              simp [hu2_Z, hu2_inH, hu2_M, hM_lt_n]
            rw [genFSCosetInnerBody_eq]; dsimp only
            rw [execDetFS_ite_fst_pos hcond1]
            simp only [ramSeq_cons_cons, ramSeq_singleton, execDetFS_seq_fst,
              execDetFS_assign_fst, execDetFS_oracleMul_fst, RAMExpr.eval_const,
              RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_sub,
              RAMState.setReg_arrs, RAMState.setReg_regs_ne _ (by decide : regHIdx ≠ regBudget),
              hHIdx, RAMState.setReg_regs_ne _ (by decide : regPowIdx ≠ regBudget),
              hC.2.2.2.2.2.2.2.2.1, hop_z,
              show (u.setReg regBudget (u.regs regBudget - 1)).setReg regZ zElem.val = u2 from rfl]
            rw [execDetFS_ite_fst_pos hcond2]
            simp only [execDetFS_seq_fst, execDetFS_store_fst, execDetFS_assign_fst,
              RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
              RAMState.setArr_regs, hu2_Z, hu2_M,
              show (u2.setArr arrInH zElem.val 1).setArr arrHList (r * M + hIdx) zElem.val = u3
                from rfl,
              hcp_eq, hZ4, hT4, hP4, hM4, RAMState.setReg_regs_ne _ (by decide : regHIdx ≠ regM),
              hHI4, uNext, B]
          rw [execDetFSLoop_succ_fst_pos hcond, hbody_eq]
          refine ih (hIdx + 1) uNext (by omega) (by omega) (by simp [uNext]) ?_
          -- Prove `CosetCore r (hIdx + 1) uNext`
          have hCov_iff : ∀ v : MonomialGroup K' L' hK',
              Covered r (hIdx + 1) v ↔ Covered r hIdx v ∨ v = v_new := by
            intro v; constructor
            · rintro (hlt_r | ⟨heq_r, hi, hhi, hhiM, hEq⟩)
              · exact Or.inl (Or.inl hlt_r)
              · by_cases hi_eq : hi = hIdx
                · subst hi_eq; right; apply hinj'
                  rw [hφ'_mkExt u_h r hrk, hu_h]; exact hEq.symm
                · exact Or.inl (Or.inr ⟨heq_r, hi, by omega, hhiM, hEq⟩)
            · rintro (hcv | rfl)
              · rcases hcv with hlt_r | ⟨heq_r, hi, hhi, hhiM, hEq⟩
                · exact Or.inl hlt_r
                · exact Or.inr ⟨heq_r, hi, by omega, hhiM, hEq⟩
              · exact Or.inr ⟨by simp [v_new, mkExt], hIdx, by omega, hltM,
                  by rw [hφ'_mkExt u_h r hrk, hu_h]⟩
          have hArrOther : ∀ a, (a ≠ arrCoord ∧ a ≠ arrHList ∧ a ≠ arrInH) →
              uNext.arrs a = u.arrs a := fun a ⟨ha1, ha2, ha3⟩ => by
            ext idx
            simp only [uNext, RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha1]
            rw [hu4.2.1 a ha1]
            simp only [u3, RAMState.setArr_arrs_ne_arr _ ha2, RAMState.setArr_arrs_ne_arr _ ha3,
              u2, RAMState.setReg_arrs]
          have hHL_next : ∀ idx, uNext.arrs arrHList idx =
              if idx = r * M + hIdx then zElem.val else u.arrs arrHList idx := fun idx => by
            simp only [uNext, RAMState.setReg_arrs,
              RAMState.setArr_arrs_ne_arr _ (by decide : arrHList ≠ arrCoord)]
            rw [hu4.2.1 arrHList (by decide)]
            by_cases hi : idx = r * M + hIdx
            · subst hi; simp [u3]
            · simp [u3, u2, hi]
          have hInH_next : ∀ idx, uNext.arrs arrInH idx =
              if idx = zElem.val then 1 else u.arrs arrInH idx := fun idx => by
            simp only [uNext, RAMState.setReg_arrs,
              RAMState.setArr_arrs_ne_arr _ (by decide : arrInH ≠ arrCoord)]
            rw [hu4.2.1 arrInH (by decide)]
            simp only [u3, RAMState.setArr_arrs_ne_arr _ (by decide : arrInH ≠ arrHList)]
            by_cases hi : idx = zElem.val
            · subst hi; simp
            · simp [u2, hi]
          have hreg_uN : ∀ reg,
              (reg ≠ regHIdx ∧ reg ≠ regM ∧ reg ≠ regJ ∧ reg ≠ regJLim ∧
                reg ≠ regZ ∧ reg ≠ regBudget) → uNext.regs reg = u.regs reg :=
            fun reg ⟨h1, h2, h3, h4, h5, h6⟩ => by
              simp only [uNext, RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2,
                RAMState.setArr_regs]
              rw [hu4.1 reg h3 h4]; simp [u3, u2, h5, h6]
          refine ⟨by rw [hreg_uN regT (by decide), hC.1], by rw [hreg_uN regN (by decide), hC.2.1],
            by rw [hreg_uN regB (by decide), hC.2.2.1],
            by rw [hreg_uN regOk (by decide), hC.2.2.2.1],
            by rw [hreg_uN regX (by decide), hC.2.2.2.2.1],
            by rw [hreg_uN regXLim (by decide), hC.2.2.2.2.2.1],
            by rw [hreg_uN regK (by decide), hC.2.2.2.2.2.2.1],
            by rw [hreg_uN regOldM (by decide), hC.2.2.2.2.2.2.2.1],
            by rw [hreg_uN regPowIdx (by decide), hC.2.2.2.2.2.2.2.2.1],
            by simp only [uNext, RAMState.setReg_regs_ne _ (by decide : regM ≠ regHIdx),
              RAMState.setReg_regs_same]; omega,
            by
              have hbu : uNext.regs regBudget = u.regs regBudget - 1 := by
                simp only [uNext, RAMState.setReg_regs_ne _ (by decide : regBudget ≠ regHIdx),
                  RAMState.setReg_regs_ne _ (by decide : regBudget ≠ regM), RAMState.setArr_regs]
                rw [hu4.1 regBudget (by decide) (by decide)]; simp [u3, u2]
              have := hC.2.2.2.2.2.2.2.2.2.2.1; omega,
            fun i => by rw [hArrOther arrGen (by decide)]; exact hC.2.2.2.2.2.2.2.2.2.2.2.1 i,
            fun i => by rw [hArrOther arrK (by decide)]; exact hC.2.2.2.2.2.2.2.2.2.2.2.2.1 i,
            fun i j hji => by
              rw [hArrOther arrLFlat (by decide)]; exact hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j hji,
            fun d hd1 hdk => by
              rw [hArrOther arrPow (by decide)]; exact hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 d hd1 hdk,
            fun idx hidx => by
              have hne : idx ≠ r * M + hIdx := by
                have := Nat.le_mul_of_pos_left M (by omega : 0 < r); omega
              rw [hHL_next idx]; simp only [hne, ↓reduceIte]
              exact hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx hidx,
            fun idx hidx => by
              rw [hHL_next idx]
              by_cases hi : idx = r * M + hIdx
              · simp only [hi, ↓reduceIte]
                exact ⟨zElem.isLt, v_new, by simp [zElem, eG], (hCov_iff v_new).mpr (Or.inr rfl)⟩
              · simp only [hi, ↓reduceIte]
                obtain ⟨hlt, v, hv, hcv⟩ := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx (by omega)
                exact ⟨hlt, v, hv, (hCov_iff v).mpr (Or.inl hcv)⟩,
            fun i₁ i₂ h1 h2 hEq => by
              rw [hHL_next i₁, hHL_next i₂] at hEq
              by_cases h1e : i₁ = r * M + hIdx <;> by_cases h2e : i₂ = r * M + hIdx
              · omega
              · simp only [h1e, h2e, ↓reduceIte] at hEq
                obtain ⟨hlt2, v2, hv2, hcv2⟩ := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₂ (by omega)
                rw [show (⟨u.arrs arrHList i₂, hlt2⟩ : Fin n) = zElem from Fin.ext hEq.symm] at hv2
                exact absurd (hinj' (by simpa [zElem, eG] using hv2) ▸ hcv2) hnotCov
              · simp only [h1e, h2e, ↓reduceIte] at hEq
                obtain ⟨hlt1, v1, hv1, hcv1⟩ := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₁ (by omega)
                rw [show (⟨u.arrs arrHList i₁, hlt1⟩ : Fin n) = zElem from Fin.ext hEq] at hv1
                exact absurd (hinj' (by simpa [zElem, eG] using hv1) ▸ hcv1) hnotCov
              · simp only [h1e, h2e, ↓reduceIte] at hEq
                exact hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₁ i₂ (by omega) (by omega) hEq,
            fun y => by
              rw [hInH_next y.val]
              by_cases hyz : y = zElem
              · subst hyz
                have hex : ∃ v : MonomialGroup K' L' hK', φ' v = eG zElem ∧
                    Covered r (hIdx + 1) v :=
                  ⟨v_new, by simp [zElem, eG], (hCov_iff v_new).mpr (Or.inr rfl)⟩
                simp [hex]
              · have hyne : y.val ≠ zElem.val := fun h => hyz (Fin.ext h)
                simp only [hyne, ↓reduceIte, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y]
                have hiff : (∃ v : MonomialGroup K' L' hK', φ' v = eG y ∧ Covered r hIdx v) ↔
                    (∃ v : MonomialGroup K' L' hK', φ' v = eG y ∧ Covered r (hIdx + 1) v) := by
                  constructor
                  · rintro ⟨v, hv, hcv⟩; exact ⟨v, hv, (hCov_iff v).mpr (Or.inl hcv)⟩
                  · rintro ⟨v, hv, hcv⟩
                    rcases (hCov_iff v).mp hcv with hcv' | rfl
                    · exact ⟨v, hv, hcv'⟩
                    · exact absurd (eG.injective (by simpa [zElem, eG] using hv.symm)) hyz
                simp only [hiff],
            fun y v hv hcv => by
              rcases (hCov_iff v).mp hcv with hcv' | rfl
              · have hyne : y ≠ zElem := fun h => by
                  subst h; exact hnotCov (hinj' (by simpa [zElem, eG] using hv) ▸ hcv')
                have hyval : y.val ≠ zElem.val := fun h => hyne (Fin.ext h)
                have hold := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 y v hv hcv'
                refine ⟨fun j => ?_, fun j hj1 hjB => ?_⟩
                · simp only [uNext, RAMState.setReg_arrs]
                  have hne := mul_add_ne_of_ne_lt hyval (by omega : j.val < B) ht_lt_B
                  rw [RAMState.setArr_arrs_ne_idx _ _ hne, hu4.2.2.1 y hyne j.val (by omega)]
                  exact hold.1 j
                · simp only [uNext, RAMState.setReg_arrs]
                  have hne := mul_add_ne_of_ne_lt hyval hjB ht_lt_B
                  rw [RAMState.setArr_arrs_ne_idx _ _ hne, hu4.2.2.1 y hyne j hjB]
                  exact hold.2 j hj1 hjB
              · have hyz : y = zElem := eG.injective (by simpa [zElem, eG] using hv.symm)
                subst hyz
                have hvh : φ' (mkExt u_h 0 hk_pos) = eG hElem := by
                  rw [hφ'_mkExt u_h 0 hk_pos]; simpa using hu_h
                have hcoord_h := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hElem
                  (mkExt u_h 0 hk_pos) hvh (Or.inl (by simp [mkExt]; omega))
                refine ⟨fun j => ?_, fun j hj1 hjB => ?_⟩
                · refine Fin.lastCases (by simp [uNext, v_new, mkExt]) (fun j₀ => ?_) j
                  simp only [uNext, RAMState.setReg_arrs, Fin.val_castSucc]
                  rw [RAMState.setArr_arrs_ne_idx _ _ (by omega), hu4.2.2.2 j₀.val (by omega)]
                  simpa [v_new, mkExt] using hcoord_h.1 j₀.castSucc
                · simp only [uNext, RAMState.setReg_arrs]
                  rw [RAMState.setArr_arrs_ne_idx _ _ (by omega), hu4.2.2.2 j hjB]
                  exact hcoord_h.2 j hj1 hjB⟩
    -- Outer `r`-loop invariant: advances `(1, 0) → (k, 0)`
    let outerBody : RAMStmt := ramSeq
      [ .assign regHIdx (.const 0),
        .whileBound (.const n) (.mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM)))
          (genFSCosetInnerBody n),
        .assign regPowIdx (.add (.reg regPowIdx) (.const 1)) ]
    have hOuterLoop : ∀ (rem r : ℕ) (u : RAMState), 1 ≤ r → r ≤ k → k - r ≤ rem →
        CosetCore r 0 u →
        CosetCore k 0
          (RAMStmt.execDetFSLoop (fun st => outerBody.execDetFS op st)
            (.mul (.reg regOk) (.lt (.reg regPowIdx) (.reg regK))) rem u).1 := by
      intro rem
      induction rem with
      | zero =>
        intro r u hr1 hrk hrem hC
        have heq : r = k := by omega
        subst heq; exact hC
      | succ rem ih =>
        intro r u hr1 hrk hrem hC
        by_cases hdone : r = k
        · subst hdone
          have hc0 : (RAMExpr.mul (.reg regOk) (.lt (.reg regPowIdx) (.reg regK))).eval u = 0 := by
            simp [hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1]
          simpa [execDetFSLoop_zero, execDetFSLoop_succ, hc0] using hC
        · have hrlt : r < k := by omega
          have hcond : (RAMExpr.mul (.reg regOk) (.lt (.reg regPowIdx) (.reg regK))).eval u ≠
            0 := by
            simp [hC.2.2.2.1, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1, hrlt]
          have hC0 : CosetCore r 0 (u.setReg regHIdx 0) := by
            rcases hC with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16,
              c17, c18, c19, c20⟩
            refine ⟨by rw [RAMState.setReg_regs_ne _ (by decide)]; exact c1,
              by rw [RAMState.setReg_regs_ne _ (by decide)]; exact c2,
              by rw [RAMState.setReg_regs_ne _ (by decide)]; exact c3,
              by rw [RAMState.setReg_regs_ne _ (by decide)]; exact c4,
              by rw [RAMState.setReg_regs_ne _ (by decide)]; exact c5,
              by rw [RAMState.setReg_regs_ne _ (by decide)]; exact c6,
              by rw [RAMState.setReg_regs_ne _ (by decide)]; exact c7,
              by rw [RAMState.setReg_regs_ne _ (by decide)]; exact c8,
              by rw [RAMState.setReg_regs_ne _ (by decide)]; exact c9,
              by rw [RAMState.setReg_regs_ne _ (by decide)]; exact c10,
              by rw [RAMState.setReg_regs_ne _ (by decide)]; exact c11,
              by simp only [RAMState.setReg_arrs]; exact c12,
              by simp only [RAMState.setReg_arrs]; exact c13,
              by simp only [RAMState.setReg_arrs]; exact c14,
              by simp only [RAMState.setReg_arrs]; exact c15,
              by simp only [RAMState.setReg_arrs]; exact c16,
              by simp only [RAMState.setReg_arrs]; exact c17,
              by simp only [RAMState.setReg_arrs]; exact c18,
              by simp only [RAMState.setReg_arrs]; exact c19,
              by simp only [RAMState.setReg_arrs]; exact c20⟩
          have hCM := hInnerLoop r hr1 hrlt n 0 (u.setReg regHIdx 0) (Nat.zero_le M) (by omega)
            (RAMState.setReg_regs_same _ _ _) hC0
          set uM := (RAMStmt.execDetFSLoop (fun st => (genFSCosetInnerBody n).execDetFS op st)
            (.mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM))) n (u.setReg regHIdx 0)).1
          have hCov_adv : ∀ v : MonomialGroup K' L' hK', Covered r M v ↔ Covered (r + 1) 0 v := by
            intro v; constructor
            · rintro (hlt | ⟨heq, _⟩) <;> exact Or.inl (by omega)
            · rintro (hlt | ⟨_, _, hhi, _, _⟩)
              · by_cases hlt' : (v.exp (Fin.last t)).val < r
                · exact Or.inl hlt'
                · have heq : (v.exp (Fin.last t)).val = r := by omega
                  obtain ⟨hi, hhi, hEq⟩ := hHList_surj (splitInit v)
                  refine Or.inr ⟨heq, hi, hhi, hhi, ?_⟩; rw [hφ'_split, heq, hEq]; simp [eG]
              · exact absurd hhi (Nat.not_lt_zero _)
          have hstep_eq : (outerBody.execDetFS op u).1 = uM.setReg regPowIdx (r + 1) := by
            simp only [outerBody, ramSeq_cons_cons, ramSeq_singleton, execDetFS_seq_fst,
              execDetFS_assign_fst, execDetFS_whileBound_fst, RAMExpr.eval_const,
              RAMExpr.eval_reg, RAMExpr.eval_add,
              show (RAMStmt.execDetFSLoop
                (fun st => (genFSCosetInnerBody n).execDetFS op st)
                (.mul (.reg regOk) (.lt (.reg regHIdx) (.reg regOldM))) n
                (u.setReg regHIdx 0)).1 = uM from rfl,
              hCM.2.2.2.2.2.2.2.2.1]
          rw [execDetFSLoop_succ_fst_pos hcond, hstep_eq]
          have hrM : r * M + M = (r + 1) * M + 0 := by ring
          have hrM' : (r - 1) * M + M = (r + 1 - 1) * M + 0 := by
            have : r - 1 + 1 = r := by omega
            calc (r - 1) * M + M = (r - 1 + 1) * M := by ring
              _ = r * M := by rw [this]
              _ = (r + 1 - 1) * M + 0 := by simp
          refine ih (r + 1) (uM.setReg regPowIdx (r + 1)) (by omega) (by omega) (by omega) ?_
          rcases hCM with ⟨m1, m2, m3, m4, m5, m6, m7, m8, _, m10, m11, m12, m13, m14, m15, m16,
            m17, m18, m19, m20⟩
          exact ⟨by rw [RAMState.setReg_regs_ne _ (by decide)]; exact m1,
            by rw [RAMState.setReg_regs_ne _ (by decide)]; exact m2,
            by rw [RAMState.setReg_regs_ne _ (by decide)]; exact m3,
            by rw [RAMState.setReg_regs_ne _ (by decide)]; exact m4,
            by rw [RAMState.setReg_regs_ne _ (by decide)]; exact m5,
            by rw [RAMState.setReg_regs_ne _ (by decide)]; exact m6,
            by rw [RAMState.setReg_regs_ne _ (by decide)]; exact m7,
            by rw [RAMState.setReg_regs_ne _ (by decide)]; exact m8,
            RAMState.setReg_regs_same _ _ _,
            by rw [RAMState.setReg_regs_ne _ (by decide), m10, hrM],
            by rw [RAMState.setReg_regs_ne _ (by decide), ← hrM']; exact m11,
            by simp only [RAMState.setReg_arrs]; exact m12,
            by simp only [RAMState.setReg_arrs]; exact m13,
            by simp only [RAMState.setReg_arrs]; exact m14,
            by simp only [RAMState.setReg_arrs]; exact m15,
            by simp only [RAMState.setReg_arrs]; exact m16,
            fun idx hidx => by
              simp only [RAMState.setReg_arrs]
              obtain ⟨hlt, v, hv, hcv⟩ := m17 idx (by omega)
              exact ⟨hlt, v, hv, (hCov_adv v).mp hcv⟩,
            fun i₁ i₂ h1 h2 => by
              simp only [RAMState.setReg_arrs]; exact m18 i₁ i₂ (by omega) (by omega),
            fun y => by simp only [RAMState.setReg_arrs, m19 y, hCov_adv],
            fun y v hv hcv => by
              simp only [RAMState.setReg_arrs]; exact m20 y v hv ((hCov_adv v).mpr hcv)⟩
    set sR := (RAMStmt.execDetFSLoop (fun st => outerBody.execDetFS op st)
      (.mul (.reg regOk) (.lt (.reg regPowIdx) (.reg regK))) n sR0).1
    have hCosetFin : CosetCore k 0 sR := hOuterLoop n 1 sR0 le_rfl (by omega) (by omega) hCoset0
    have hCovAll : ∀ v : MonomialGroup K' L' hK', Covered k 0 v := fun v =>
      Or.inl (by simpa [K'] using (v.exp (Fin.last t)).isLt)
    rcases hCosetFin with ⟨f1, f2, f3, f4, f5, f6, _, _, _, f10, f11, f12, f13, f14, _, _, f17,
      f18, f19, f20⟩
    have hstep_fin : ((genFSStepProg n).execDetFS op s).1 = sR.setReg regT (t + 1) := by
      have hk1 : 1 < k := by omega
      have hcond1 : (RAMExpr.mul (.reg regOk) (.eq (.load arrInH (.reg regX)) (.const 0))).eval s ≠
          0 := by simp [hOk, hX, hin0]
      have hcond2 : (RAMExpr.lt (.reg regT) (.const (Nat.log 2 n + 1))).eval s ≠ 0 := by
        simp [hT, show t < Nat.log 2 n + 1 from ht_lt_B]
      have hGood : (RAMExpr.mul (.reg regOk)
          (.mul (.reg regHit)
            (.mul (.lt (.const 1) (.reg regK)) (.lt (.const 0) (.reg regM))))).eval sW ≠ 0 := by
        simp [hW_Ok, hW_Hit, hW_K, hk1, hW_M, show 0 < ∏ i : Fin t, K i from hMpos]
      have hLF_M : sLF.regs regM = M := by
        rw [hLF_inv.1 regM (by decide) (by decide)]; simp [sLF0, hW_M, M]
      have hcpLF_eq : ((forUpProg regJ regJLim (.reg regT)
          (.store arrLFlat (.add (.mul (.reg regT) (.const (Nat.log 2 n + 1))) (.reg regJ))
            (.load arrCoord
              (.add (.mul (.reg regCur) (.const (Nat.log 2 n + 1))) (.reg regJ))))).execDetFS
          op sLF0).1 = sLF := execDetFS_pure_fst op (forUpProg_isPure trivial : cpLF.IsPure) sLF0
      rw [genFSStepProg_eq]; dsimp only
      rw [execDetFS_ite_fst_pos hcond1, execDetFS_ite_fst_pos hcond2]
      simp only [ramSeq_cons_cons, ramSeq_singleton, execDetFS_seq_fst, execDetFS_assign_fst,
        execDetFS_store_fst, execDetFS_whileBound_fst, RAMExpr.eval_const, RAMExpr.eval_reg, hX,
        RAMState.setReg_regs_ne _ (by decide : regX ≠ regCur),
        RAMState.setReg_regs_ne _ (by decide : regX ≠ regK),
        RAMState.setReg_regs_ne _ (by decide : regX ≠ regHit),
        show (((s.setReg regCur m).setReg regK 1).setReg regHit 0).setArr arrPow 1 m = s0 from rfl,
        show (RAMStmt.execDetFSLoop (fun st => genFSOrderBody.execDetFS op st)
          (.mul (.reg regOk) (.eq (.reg regHit) (.const 0))) n s0).1 = sW from rfl]
      have hsR_eq : (RAMStmt.execDetFSLoop (fun st => outerBody.execDetFS op st)
          (.mul (.reg regOk) (.lt (.reg regPowIdx) (.reg regK))) n sR0).1 = sR := rfl
      simp only [outerBody, ramSeq_cons_cons, ramSeq_singleton] at hsR_eq
      rw [execDetFS_ite_fst_pos hGood]
      simp only [execDetFS_seq_fst, execDetFS_store_fst, execDetFS_assign_fst,
        execDetFS_whileBound_fst, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add,
        RAMState.setArr_regs, hW_T, hW_X, hW_K,
        show (sW.setArr arrGen t m).setArr arrK t k = sLF0 from rfl, hcpLF_eq, hLF_M,
        show (sLF.setReg regOldM M).setReg regPowIdx 1 = sR0 from rfl, hsR_eq, f1]
    dsimp only; rw [hstep_fin]
    refine ⟨by rw [RAMState.setReg_regs_ne _ (by decide)]; exact f5,
      by rw [RAMState.setReg_regs_ne _ (by decide)]; exact f6, ?_⟩
    set sOut := (sR.setReg regT (t + 1)).setReg regX (m + 1)
    have hBudOut : 2 * n ≤ sOut.regs regBudget + 2 * (∏ i : Fin (t + 1), K' i - 1) := by
      have h1 : sOut.regs regBudget + (k - 1) + (k - 1) * M = s.regs regBudget := by
        simp only [sOut, RAMState.setReg_regs_ne _ (by decide : regBudget ≠ regX),
          RAMState.setReg_regs_ne _ (by decide : regBudget ≠ regT)]; simpa using f11
      have h2 : k - 1 ≤ (k - 1) * M := Nat.le_mul_of_pos_right _ hMpos
      have h3 : (k - 1) * M + M = M * k := by
        have : k - 1 + 1 = k := by omega
        calc (k - 1) * M + M = (k - 1 + 1) * M := by ring
          _ = M * k := by rw [this, mul_comm]
      have h4 := hBudget; rw [hprod']; omega
    have hprod_km : ∏ i : Fin (t + 1), K' i = k * M + 0 := by rw [hprod', mul_comm, add_zero]
    refine ⟨{
      t := t + 1, K := K', L := L', a := a', hK2 := hK'2, hLlt := hL'lt, hrel := hrel',
      hinj := hinj',
      hN := by simp only [sOut, RAMState.setReg_regs_ne _ (by decide : regN ≠ regX),
        RAMState.setReg_regs_ne _ (by decide : regN ≠ regT)]; exact f2,
      hB := by simp only [sOut, RAMState.setReg_regs_ne _ (by decide : regB ≠ regX),
        RAMState.setReg_regs_ne _ (by decide : regB ≠ regT), f3, B],
      hT := by simp only [sOut, RAMState.setReg_regs_ne _ (by decide : regT ≠ regX),
        RAMState.setReg_regs_same],
      hM := (by simp only [sOut, RAMState.setReg_regs_ne _ (by decide : regM ≠ regX),
        RAMState.setReg_regs_ne _ (by decide : regM ≠ regT), f10, hprod']; ring),
      hOk := by simp only [sOut, RAMState.setReg_regs_ne _ (by decide : regOk ≠ regX),
        RAMState.setReg_regs_ne _ (by decide : regOk ≠ regT)]; exact f4,
      hBudget := hBudOut,
      hGen := by simp only [sOut, RAMState.setReg_arrs]; exact f12,
      hKarr := by simp only [sOut, RAMState.setReg_arrs]; exact f13,
      hLFarr := by simp only [sOut, RAMState.setReg_arrs]; exact f14,
      hInH := fun y => by simp only [sOut, RAMState.setReg_arrs, f19 y, hCovAll, and_true]; rfl,
      hHList_lt := fun idx hidx => by
        simp only [sOut, RAMState.setReg_arrs]; exact (f17 idx (hprod_km ▸ hidx)).1,
      hHList_nodup := fun i₁ i₂ h1 h2 => by
        simp only [sOut, RAMState.setReg_arrs]
        exact f18 i₁ i₂ (hprod_km ▸ h1) (hprod_km ▸ h2),
      hHList_mem := fun idx hidx => by
        simp only [sOut, RAMState.setReg_arrs]
        let ⟨_, v, hv, _⟩ := f17 idx (hprod_km ▸ hidx); exact ⟨v, hv⟩,
      hCoord := fun y v hv => by
        simp only [sOut, RAMState.setReg_arrs]; exact (f20 y v hv (hCovAll v)).1,
      hCoordZero := fun y v hv => by
        simp only [sOut, RAMState.setReg_arrs]; exact (f20 y v hv (hCovAll v)).2,
      hCovered := fun y hy => by
        by_cases hym : y.val = m
        · rw [show y = x from Fin.ext hym]; refine ⟨mkExt 1 1 (by omega), ?_⟩
          rw [hφ'_mkExt 1 1 (by omega), map_one, one_mul, pow_one]
        · obtain ⟨u, hu⟩ := hCovered y (by omega)
          exact ⟨mkExt u 0 hk_pos, by rw [hφ'_mkExt u 0 hk_pos]; simpa using hu⟩ }⟩

/-! ### Phase 3 Packing & Full `generatorsFSProg_spec` (`Lemma \ref{AlgGabelian21}`, FS Part) -/

/-- **Full specification of `generatorsFSProg n` (`Lemma \ref{AlgGabelian21}`, FS part,
`main.tex:206-218`)**: on every finite abelian group `(Fin n, g.mul)` (`n ≥ 1`),
`generatorsFSProg n` deterministically produces `t ≤ Nat.log 2 n` generators `a : Fin t → Fin n`
in `arrGen`, orders `K : Fin t → ℕ` (`2 ≤ K i`, `∏ K i = n`) in `arrK`, and triangular relations
`L` (`j < i → L i j < K j`, `i ≤ j → L i j = 0`) in `arrL` (`RAMHasKL K L`) such that
`evalHom K L hK ((onGroupEquiv g).symm ∘ a) hrel` is bijective (`Γ(K, L) ≃* OnGroup g`),
using at most `3 * n` queries and `400 * n * (Nat.log 2 n + 3) + 600` RAM steps. -/
theorem generatorsFSProg_spec {n : ℕ} [NeZero n] (g : CommGroup (Fin n)) (s₀ : RAMState) :
    let op : Fin n → Fin n → Fin n := g.mul
    ∃ (t : ℕ) (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (a : Fin t → Fin n)
      (hK2 : ∀ i, 2 ≤ K i)
      (hrel : ∀ i : Fin t,
        ((onGroupEquiv g).symm (a i)) ^ K i =
          ∏ j ∈ Finset.univ.filter (fun j : Fin t => j < i),
            ((onGroupEquiv g).symm (a j)) ^ L i j),
      let res := (generatorsFSProg n).execDetFS op s₀
      fsEval ((generatorsFSProg n).compileFS n s₀) op = PMF.pure res ∧
      res.1.regs regOk = 1 ∧
      t ≤ Nat.log 2 n ∧
      (∏ i : Fin t, K i) = n ∧
      (∀ i j : Fin t, j < i → L i j < K j) ∧
      (∀ i j : Fin t, i ≤ j → L i j = 0) ∧
      RAMHasKL K L res.1 ∧
      (∀ i : Fin t, res.1.arrs arrGen i.val = (a i).val) ∧
      Function.Bijective
        (evalHom K L (fun i => by have := hK2 i; omega)
          (fun i => (onGroupEquiv g).symm (a i)) hrel) ∧
      res.2.2 ≤ 3 * n ∧
      res.2.1 ≤ 400 * n * (Nat.log 2 n + 3) + 600 := by
  intro op
  have hop_eq : op = fun x y => (onGroupEquiv g) ((onGroupEquiv g).symm x * (onGroupEquiv g).symm y)
      := by
    funext x y
    rw [onGroupEquiv_apply, onGroup_mul_val, onGroupEquiv_symm_apply, onGroupEquiv_symm_apply]
  set B := Nat.log 2 n + 1
  set s1 := ((genFSInitProg n).execDetFS op s₀).1
  obtain ⟨hInv0⟩ : Nonempty (GenFSInv g 0 s1) := by
    have h0 := genFSInitProg_detFS_spec g s₀
    simpa [s1, ← hop_eq] using h0
  have hMain := forUpProg_detFS_spec op (by decide : regX ≠ regXLim) (.const n) (genFSStepProg n) s1
    (fun m s => Nonempty (GenFSInv g m s))
    ⟨genFSInv_setReg_other
      (genFSInv_setReg_other hInv0 regXLim (RAMExpr.eval s1 (.const n)) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
      regX 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    (fun m s hm hX hXL ⟨hInv⟩ => by
      have hst := genFSStepProg_detFS_spec g m (by simpa using hm) s hInv hX
        (by simpa using hXL)
      simpa [← hop_eq] using hst)
  set s2 := ((genFSMainProg n).execDetFS op s1).1
  obtain ⟨hInvN⟩ : Nonempty (GenFSInv g n s2) := by
    simpa [s2, genFSMainProg_eq] using hMain.2.2
  rcases hInvN with ⟨t, K, L0, a, hK2, hLlt, hrel0, hinj0, hN, hB, hT, hM, hOk, hBudget, hGen,
    hKarr, hLFarr, hInH, hHList_lt, hHList_nodup, hHList_mem, hCoord, hCoordZero, hCovered⟩
  let L : Fin t → Fin t → ℕ := fun i j => if j < i then L0 i j else 0
  let hK : ∀ i, 0 < K i := fun i => by have := hK2 i; omega
  have hrelL : ∀ i : Fin t,
      ((onGroupEquiv g).symm (a i)) ^ K i =
        ∏ j ∈ Finset.univ.filter (fun j : Fin t => j < i),
          ((onGroupEquiv g).symm (a j)) ^ L i j := by
    intro i; rw [hrel0 i]
    refine Finset.prod_congr rfl fun j hj => by simp [L, (Finset.mem_filter.mp hj).2]
  have hφ_eq : ∀ u : MonomialGroup K L hK,
      evalHom K L hK (fun i => (onGroupEquiv g).symm (a i)) hrelL u =
        evalHom K L0 hK (fun i => (onGroupEquiv g).symm (a i)) hrel0 ⟨u.exp⟩ := by
    intro u; rw [evalHom_apply, evalHom_apply]
  have hsurj0 : Function.Surjective
      (evalHom K L0 hK (fun i => (onGroupEquiv g).symm (a i)) hrel0) := by
    intro y; obtain ⟨u, hu⟩ := hCovered (onGroupEquiv g y) (onGroupEquiv g y).isLt
    exact ⟨u, by simpa using hu⟩
  have hbij0 : Function.Bijective
      (evalHom K L0 hK (fun i => (onGroupEquiv g).symm (a i)) hrel0) := ⟨hinj0, hsurj0⟩
  have hbijL : Function.Bijective
      (evalHom K L hK (fun i => (onGroupEquiv g).symm (a i)) hrelL) := by
    constructor
    · intro u v hEq
      have h1 : (⟨u.exp⟩ : MonomialGroup K L0 hK) = ⟨v.exp⟩ :=
        hinj0 (by rw [← hφ_eq u, ← hφ_eq v]; exact hEq)
      ext i; exact congrArg (fun z : MonomialGroup K L0 hK => (z.exp i).val) h1
    · intro y; obtain ⟨u, hu⟩ := hsurj0 y; exact ⟨⟨u.exp⟩, by simpa [hφ_eq] using hu⟩
  have hprod_n : ∏ i : Fin t, K i = n := by
    have hc := Fintype.card_congr (Equiv.ofBijective _ hbij0)
    rw [card_monomialGroup] at hc
    have hcg : Fintype.card (OnGroup g) = n := by
      rw [Fintype.card_congr (onGroupEquiv g), Fintype.card_fin]
    omega
  have ht_le : t ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (by rw [← hprod_n]; exact pow_two_le_prod_K hK2)
  -- Trace Phase 3 (`genFSPackProg n`) cleanly on `s2`
  let innerBody : RAMStmt :=
    .ite (.lt (.reg regJ) (.reg regX))
      (.store arrL (.add (.mul (.reg regX) (.reg regT)) (.reg regJ))
        (.load arrLFlat (.add (.mul (.reg regX) (.const B)) (.reg regJ))))
      (.store arrL (.add (.mul (.reg regX) (.reg regT)) (.reg regJ)) (.const 0))
  let outerBody := forUpProg regJ regJLim (.reg regT) innerBody
  let PackInv (imax : ℕ) (u : RAMState) : Prop :=
    u.regs regT = t ∧ u.regs regOk = 1 ∧
    (∀ a, a ≠ arrL → u.arrs a = s2.arrs a) ∧
    (∀ i : Fin t, i.val < imax → ∀ j : Fin t, u.arrs arrL (i.val * t + j.val) = L i j)
  have hPackOut := forUpProg_spec (by decide : regX ≠ regXLim) (.reg regT) outerBody s2 PackInv
    (30 * B + 10)
    ⟨by simp [hT], by simp [hOk], fun _ _ => by simp,
     fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun i u hilt hX hXL ⟨huT, huOk, huArr, huL⟩ => by
      have hit : i < t := by simpa [hT] using hilt
      let InInv (jmax : ℕ) (v : RAMState) : Prop :=
        v.regs regX = i ∧ v.regs regXLim = t ∧ v.regs regT = t ∧ v.regs regOk = 1 ∧
        (∀ a, a ≠ arrL → v.arrs a = s2.arrs a) ∧
        (∀ i' : Fin t, i'.val < i → ∀ j' : Fin t, v.arrs arrL (i'.val * t + j'.val) = L i' j') ∧
        (∀ j' : Fin t, j'.val < jmax → v.arrs arrL (i * t + j'.val) = L ⟨i, hit⟩ j')
      have hIn := forUpProg_spec (by decide : regJ ≠ regJLim) (.reg regT) innerBody u InInv 22
        ⟨by simp [hX], by simpa [hT] using hXL, by simp [huT], by simp [huOk],
         fun a ha => by simp [huArr a ha], fun i' hi' => by simp [huL i' hi'],
         fun _ h => absurd h (Nat.not_lt_zero _)⟩
        (fun j v hjlt hJ hJL ⟨hvX, hvXL, hvT, hvOk, hvArr, hvOld, hvNew⟩ => by
          have hjt : j < t := by simpa [huT] using hjlt
          have hLFij : j < i → v.arrs arrLFlat (i * B + j) = L0 ⟨i, hit⟩ ⟨j, hjt⟩ := fun hji => by
            rw [hvArr arrLFlat (by decide)]
            exact hLFarr ⟨i, hit⟩ ⟨j, hjt⟩ hji
          have hval : (if j < i then v.arrs arrLFlat (i * B + j) else 0) = L ⟨i, hit⟩ ⟨j, hjt⟩ := by
            by_cases hji : j < i
            · simp only [hji, ↓reduceIte, hLFij hji, L]
              have : (⟨j, hjt⟩ : Fin t) < ⟨i, hit⟩ := hji; simp [this]
            · simp only [hji, ↓reduceIte, L]
              have : ¬ (⟨j, hjt⟩ : Fin t) < ⟨i, hit⟩ := fun h => hji h; simp [this]
          have hst_in : (innerBody.execPure v).1 =
              v.setArr arrL (i * t + j) (L ⟨i, hit⟩ ⟨j, hjt⟩) := by
            by_cases hji : j < i
            · simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
                RAMExpr.eval_mul, RAMExpr.eval_lt, hJ, hvX, hvT, hji, ↓reduceIte,
                  ite_one_ne_zero]; rw [← hval]; simp only [hji, ↓reduceIte]
            · simp only [innerBody, RAMStmt.execPure_store, RAMStmt.execPure_ite,
                RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
                RAMExpr.eval_mul, RAMExpr.eval_lt, hJ, hvX, hvT, hji, ↓reduceIte,
                ite_zero_ne_zero]; rw [← hval]; simp only [hji, ↓reduceIte]
          have hc_in : (innerBody.execPure v).2 ≤ 22 := by
            by_cases hji : j < i <;>
              simp [innerBody, hJ, hvX, hji]
          rw [hst_in]
          refine ⟨by simp [hJ], by simp [hJL],
            ⟨by simp [hvX], by simp [hvXL], by simp [hvT], by simp [hvOk],
             fun a ha => by ext idx; simp [RAMState.setArr_arrs_ne_arr _ ha, hvArr a ha],
             fun i' hi' j' => by
               simp only [RAMState.setReg_arrs]
               have hne := mul_add_ne_of_ne_lt (by omega : i'.val ≠ i) j'.isLt hjt
               rw [RAMState.setArr_arrs_ne_idx _ _ hne]; exact hvOld i' hi' j',
             fun j' hj' => by
               simp only [RAMState.setReg_arrs]
               by_cases hjeq : j'.val = j
               · have hfin : j' = ⟨j, hjt⟩ := Fin.ext hjeq
                 rw [hjeq, RAMState.setArr_arrs_same, hfin]
               · rw [RAMState.setArr_arrs_ne_idx _ _ (by omega)]; exact hvNew j' (by omega)⟩,
            hc_in⟩)
      have hinv := hIn.2.2.1; have hcin := hIn.2.2.2
      have hut : RAMExpr.eval u (.reg regT) = t := by simpa using huT
      rw [hut] at hinv hcin
      dsimp only [outerBody]
      refine ⟨hinv.1, by simpa [hT] using hinv.2.1,
        ⟨by simp [hinv.2.2.1], by simp [hinv.2.2.2.1],
         fun a ha => by simp [hinv.2.2.2.2.1 a ha],
         fun i' hi' j' => by
           simp only [RAMState.setReg_arrs]
           by_cases hieq : i'.val = i
           · have hfin : i' = ⟨i, hit⟩ := Fin.ext hieq
             rw [hieq, hfin]; exact hinv.2.2.2.2.2.2 j' j'.isLt
           · exact hinv.2.2.2.2.2.1 i' (by omega) j'⟩, ?_⟩
      simp only [RAMExpr.cost_reg] at hcin
      have : t * 29 ≤ 30 * B := by
        have := Nat.mul_le_mul_right 29 (show t ≤ B by omega); omega
      omega)
  have hPackFin : PackInv t (((genFSPackProg n).execPure s2).1) := by
    have h1 : PackInv t ((forUpProg regX regXLim (.reg regT) outerBody).execPure s2).1 := by
      simpa [hT] using hPackOut.2.2.1
    simpa [genFSPackProg_eq, hOk, hM, hprod_n, hT, show t ≤ B by omega, outerBody, innerBody, B]
      using h1
  have hfin_st : ((generatorsFSProg n).execDetFS op s₀).1 = ((genFSPackProg n).execPure s2).1 := by
    rw [generatorsFSProg_eq]
    simp only [ramSeq_cons_cons, ramSeq_singleton, execDetFS_seq_fst,
      show ((genFSInitProg n).execDetFS op s₀).1 = s1 from rfl,
      show ((genFSMainProg n).execDetFS op s1).1 = s2 from rfl,
      execDetFS_pure_fst op (genFSPackProg_isPure n)]
  have hfs := (generatorsFSProg n).fsEval_compileFS_of_isDetFS op (generatorsFSProg_isDetFS n) s₀
  have hmem_sup : (generatorsFSProg n).execDetFS op s₀ ∈
      ((generatorsFSProg n).compileFS n s₀).support := by
    have h1 : (generatorsFSProg n).execDetFS op s₀ ∈
        (fsEval ((generatorsFSProg n).compileFS n s₀) op).support := by
      rw [hfs, PMF.support_pure]; exact Set.mem_singleton _
    exact mem_support_of_mem_support_fsEval h1
  have hbounds := generatorsFSProg_support_bounds s₀ _ hmem_sup
  refine ⟨t, K, L, a, hK2, hrelL, hfs, ?_, ht_le, hprod_n,
    fun i j hji => by simp [L, hji, hLlt i j hji],
    fun i j hij => by simp [L, show ¬ j < i from not_lt.mpr hij],
    ?_, ?_, hbijL, hbounds.1, hbounds.2⟩
  · rw [hfin_st]; exact hPackFin.2.1
  · rw [hfin_st]
    exact ⟨hPackFin.1,
      fun i => by rw [hPackFin.2.2.1 arrK (by decide)]; exact hKarr i,
      fun i j => hPackFin.2.2.2 i i.isLt j⟩
  · intro i
    rw [hfin_st, hPackFin.2.2.1 arrGen (by decide)]; exact hGen i

end Papers.arxiv_2606_23162
