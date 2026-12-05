module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02751.EffectiveCentral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective Central Embeddings, Reduced Norms, and Monic Bounds

This file builds genuine Turing-computable (`Mathlib.Computability.Computable`) algorithms for:
1. Expanding `p(T) ↦ p(t^m)` and embedding `CentralBase K m → RatFunc K` (`expandPolyCode`,
   `centralBaseToRatFuncCode`) and `F[X] → L[x; σ]` (`centralEmbedCode`);
2. Computable reduced norm `effReducedNorm` in any cyclic skew polynomial ring `L[x; σ]` with
   `IsCyclicFixed F σ m` via `matDetFixed` over `L(X)`;
3. Computable monic bound `effMonicBound` via minimum-degree divisor search over subproducts of an
   irreducible factorization of `effReducedNorm`.

## Main definitions

- `Papers.arxiv_2607_02751.expandPolyCode`, `centralBaseToRatFuncCode`, `centralEmbedCode`.
- `Papers.arxiv_2607_02751.effReducedNorm`, `effMonicBound`.

## Main results

- `Papers.arxiv_2607_02751.centralBaseToRatFuncCode_val`, `comp_centralBaseToRatFuncCode`.
- `Papers.arxiv_2607_02751.skewVal_centralEmbedCode`, `comp_centralEmbedCode`.
- `Papers.arxiv_2607_02751.effReducedNorm_eq`, `comp_effReducedNorm`.
- `Papers.arxiv_2607_02751.effMonicBound_eq`, `comp_effMonicBound`.
-/

public section

open scoped Polynomial NumberField
open TauCeti

namespace Papers.arxiv_2607_02751

section EffectiveNormAndBound

/-! ### Effective Central Embedding, Reduced Norm, and Monic Bound -/

/-- Expand a polynomial code `p(T)` to `p(T^m)` by inserting `m - 1` zeros between coefficients. -/
def expandPolyCode {F : Type*} [Field F] (E : EffectiveField F) (m : ℕ) (p : List E.Code) :
    List E.Code :=
  p.flatMap fun c => c :: List.replicate (m - 1) E.zero

theorem polyVal_expandPolyCode {F : Type*} [Field F] (E : EffectiveField F)
    {m : ℕ} (hm : 0 < m) (p : List E.Code) :
    polyVal E (expandPolyCode E m p) = (polyVal E p).comp (Polynomial.X ^ m) := by
  induction p with
  | nil => simp [expandPolyCode, polyVal_nil]
  | cons c cs ih =>
    rw [expandPolyCode, List.flatMap_cons, List.cons_append, polyVal_cons, polyVal_cons,
      Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
      ← expandPolyCode, ← ih]
    congr 1
    have hrep : ∀ (k : ℕ) (t : List E.Code),
        polyVal E (List.replicate k E.zero ++ t) = Polynomial.X ^ k * polyVal E t := by
      intro k t
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.replicate_succ, List.cons_append, polyVal_cons, E.val_zero, map_zero, zero_add,
          ihk, pow_succ', mul_assoc]
    rw [hrep (m - 1), ← mul_assoc, ← pow_succ', show m - 1 + 1 = m by omega]

private theorem comp_expandPolyCode_aux {C : Type} [Primcodable C] (zero : C) (m : ℕ) :
    Computable (fun p : List C => p.flatMap fun c => c :: List.replicate (m - 1) zero) :=
  computable_list_flatMap Computable.id
    (Computable₂.comp Primrec.list_cons.to_comp Computable.snd
      (Computable.const (List.replicate (m - 1) zero)))

theorem comp_expandPolyCode {F : Type*} [Field F] (E : EffectiveField F) (m : ℕ) :
    @Computable (List E.Code) (List E.Code)
      (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim) (expandPolyCode E m) :=
  @comp_expandPolyCode_aux E.Code E.prim E.zero m

/-- Computable inclusion `CentralBase K m → RatFunc K` sending `p(T)/q(T) ↦ p(t^m)/q(t^m)`. -/
noncomputable def centralBaseToRatFuncCode {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) (c : (effectiveCentralBase E hm).Code) : (effectiveRatFunc E).Code :=
  let pq := effectiveRatFunc_parts E (centralToRatFuncCode E hm c)
  effectiveRatFunc_mk E (expandPolyCode E m pq.1, expandPolyCode E m pq.2)

theorem centralBaseToRatFuncCode_val {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) (c : (effectiveCentralBase E hm).Code) :
    (effectiveRatFunc E).val (centralBaseToRatFuncCode E hm c) =
      algebraMap (CentralBase K m) (RatFunc K) ((effectiveCentralBase E hm).val c) := by
  have hpoly_val : ∀ p : K[X],
      ((centralBaseEquivRatFunc K hm (algebraMap K[X] (RatFunc K) p) : CentralBase K m) :
        RatFunc K) = algebraMap K[X] (RatFunc K) (p.comp (Polynomial.X ^ m)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, Polynomial.add_comp, IntermediateField.coe_add, ha, hb]
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
        IntermediateField.coe_mul, IntermediateField.coe_pow, centralBaseEquivRatFunc_X]
      congr 1
      have hC : centralBaseEquivRatFunc K hm (RatFunc.C a) = algebraMap K (CentralBase K m) a := by
        rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
      rw [hC]; rfl
  rw [centralBaseToRatFuncCode, effectiveRatFunc_mk_val, polyVal_expandPolyCode E hm,
    polyVal_expandPolyCode E hm, ← hpoly_val, ← hpoly_val]
  set r := (effectiveRatFunc E).val (centralToRatFuncCode E hm c)
  have hparts := effectiveRatFunc_parts_val E (centralToRatFuncCode E hm c)
  have hr_eq : r = (centralBaseEquivRatFunc K hm).symm ((effectiveCentralBase E hm).val c) :=
    centralToRatFuncCode_val E hm c
  have hval_div :
      (((centralBaseEquivRatFunc K hm r : CentralBase K m) : RatFunc K)) =
        ((centralBaseEquivRatFunc K hm
          (algebraMap K[X] (RatFunc K) (polyVal E (effectiveRatFunc_parts E
            (centralToRatFuncCode E hm c)).1)) : CentralBase K m) : RatFunc K) /
        ((centralBaseEquivRatFunc K hm
          (algebraMap K[X] (RatFunc K) (polyVal E (effectiveRatFunc_parts E
            (centralToRatFuncCode E hm c)).2)) : CentralBase K m) : RatFunc K) := by
    rw [← IntermediateField.coe_div, ← map_div₀, hparts]
  rw [← hval_div, hr_eq, AlgEquiv.apply_symm_apply]
  rfl

theorem comp_centralBaseToRatFuncCode {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) :
    @Computable (effectiveCentralBase E hm).Code (effectiveRatFunc E).Code
      (effectiveCentralBase E hm).prim (effectiveRatFunc E).prim
      (centralBaseToRatFuncCode E hm) := by
  let _ : Primcodable E.Code := E.prim
  let _ : Primcodable (effectiveRatFunc E).Code := (effectiveRatFunc E).prim
  let _ : Primcodable (effectiveCentralBase E hm).Code := (effectiveCentralBase E hm).prim
  have hpq := (comp_effectiveRatFunc_parts E).comp (comp_centralToRatFuncCode E hm)
  exact (comp_effectiveRatFunc_mk E).comp
    (Computable.pair ((comp_expandPolyCode E m).comp (Computable.fst.comp hpq))
      ((comp_expandPolyCode E m).comp (Computable.snd.comp hpq)))

/-- Computable central embedding `F[X] → L[x; σ]` sending `∑ c_k χ^k ↦ ∑ emb(c_k) x^{m k}`. -/
def centralEmbedCode {F L : Type*} [Field F] [Field L]
    (EF : EffectiveField F) (EL : EffectiveField L) (emb : EF.Code → EL.Code)
    (m : ℕ) (p : List EF.Code) : List EL.Code :=
  expandPolyCode EL m (p.map emb)

theorem skewVal_centralEmbedCode {F L : Type*} [Field F] [Field L] [Algebra F L]
    {σ : L ≃ₐ[F] L} {m : ℕ} (hm : 0 < m)
    (EF : EffectiveField F) (EL : EffectiveField L) (emb : EF.Code → EL.Code)
    (hemb : ∀ c, EL.val (emb c) = algebraMap F L (EF.val c)) (p : List EF.Code) :
    skewVal EL σ (centralEmbedCode EF EL emb m p) = centralEmbed σ m (polyVal EF p) := by
  ext n
  rw [skewVal_coeff, coeff_centralEmbed σ hm, polyVal_coeff]
  have hexp : ∀ (l : List EF.Code) (n : ℕ),
      (expandPolyCode EL m (l.map emb)).getD n EL.zero =
        if m ∣ n then if n / m < l.length then emb (l.getD (n / m) EF.zero) else EL.zero
        else EL.zero := by
    intro l
    induction l with
    | nil => intro n; simp [expandPolyCode]
    | cons a t ih =>
      intro n
      rw [List.map_cons, expandPolyCode, List.flatMap_cons, List.cons_append]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · by_cases hnm : n < m
        · have hndiv : ¬ m ∣ n := fun ⟨q, hq⟩ => by
            cases q with
            | zero => simp at hq; omega
            | succ q => nlinarith
          simp only [hndiv, ↓reduceIte]
          cases n with
          | zero => omega
          | succ n' =>
            rw [List.getD_cons_succ, list_getD_of_lt _ _ (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_replicate]
        · have hge : m ≤ n := by omega
          have hrep_drop : ∀ (k : ℕ) (xs : List EL.Code) (idx : ℕ), k ≤ idx →
              (List.replicate k EL.zero ++ xs).getD idx EL.zero = xs.getD (idx - k) EL.zero := by
            intro k
            induction k with
            | zero => intro xs idx _; simp
            | succ k ihk =>
              intro xs idx hidx
              cases idx with
              | zero => omega
              | succ idx' =>
                rw [List.replicate_succ, List.cons_append, List.getD_cons_succ,
                  ihk xs idx' (by omega), Nat.succ_sub_succ]
          have hstep : (emb a :: (List.replicate (m - 1) EL.zero ++
              expandPolyCode EL m (t.map emb))).getD n EL.zero =
              (expandPolyCode EL m (t.map emb)).getD (n - m) EL.zero := by
            cases n with
            | zero => omega
            | succ n' =>
              rw [List.getD_cons_succ, hrep_drop (m - 1) _ n' (by omega)]
              congr 1; omega
          rw [← expandPolyCode, hstep, ih (n - m)]
          have hdiv_iff : m ∣ n - m ↔ m ∣ n := by
            constructor
            · rintro ⟨q, hq⟩; exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
            · rintro ⟨q, hq⟩
              cases q with
              | zero => simp at hq; omega
              | succ q => exact ⟨q, by rw [mul_add, mul_one] at hq; omega⟩
          have hq_eq : n / m = (n - m) / m + 1 := by
            have h1 : n = n - m + m := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_div_right _ hm]
          by_cases hd : m ∣ n
          · have hd' : m ∣ n - m := hdiv_iff.mpr hd
            simp only [hd, hd', ↓reduceIte, hq_eq, List.length_cons, Nat.add_lt_add_iff_right,
              List.getD_cons_succ]
          · have hd' : ¬ m ∣ n - m := fun h => hd (hdiv_iff.mp h)
            simp only [hd, hd', ↓reduceIte]
  rw [centralEmbedCode, hexp p n]
  split_ifs with hd hlt
  · exact hemb _
  · rw [list_getD_of_le _ _ (not_lt.mp hlt), EF.val_zero, map_zero, EL.val_zero]
  · exact EL.val_zero

theorem comp_centralEmbedCode {F L : Type*} [Field F] [Field L]
    (EF : EffectiveField F) (EL : EffectiveField L) (emb : EF.Code → EL.Code)
    (hcomp_emb : @Computable EF.Code EL.Code EF.prim EL.prim emb) (m : ℕ) :
    @Computable (List EF.Code) (List EL.Code)
      (@Primcodable.list _ EF.prim) (@Primcodable.list _ EL.prim)
      (centralEmbedCode EF EL emb m) := by
  let _ : Primcodable EF.Code := EF.prim
  let _ : Primcodable EL.Code := EL.prim
  exact (comp_expandPolyCode EL m).comp
    (computable_list_map Computable.id (hcomp_emb.comp Computable.snd).to₂)

/-- Iterate `f` `k` times. -/
private def iterFun {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => f (iterFun f k x)

/-- Effective `m × m` reduced-norm matrix over `effectiveRatFunc EL` for `g ∈ L[x; σ]`.
Uses `σ⁻¹ = σ^(m - 1)` so `σ⁻¹ ^ i = σ ^ (i * (m - 1))` directly from `A.act`. -/
noncomputable def effReducedNormMatrix {F L : Type*} [Field F] [Field L] [Algebra F L]
    (EL : EffectiveField L) {σ : L ≃ₐ[F] L} (A : EffectiveSkewAut EL σ) (m : ℕ)
    (g : List EL.Code) : List (List (effectiveRatFunc EL).Code) :=
  (List.range m).map fun i =>
    (List.range m).map fun k =>
      let gk := skewMul EL A g (List.replicate k EL.zero ++ [EL.one])
      let qMax := gk.length / m + 1
      let entryPoly : List EL.Code := (List.range qMax).map fun q =>
        iterFun A.act (i * (m - 1)) (gk.getD (q * m + i) EL.zero)
      effectiveRatFunc_mk EL (entryPoly, polyOne EL)

private noncomputable def effReducedNormDet {F L : Type*} [Field F] [Field L] [Algebra F L]
    (EL : EffectiveField L) {σ : L ≃ₐ[F] L} (A : EffectiveSkewAut EL σ) (m : ℕ)
    (g : List EL.Code) : List EL.Code :=
  let d_rf := matDetFixed (effectiveRatFunc EL) m (effReducedNormMatrix EL A m g)
  let parts := effectiveRatFunc_parts EL d_rf
  (polyDivMod EL parts.1 parts.2).1

private theorem effReducedNormDet_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    (EL : EffectiveField L) {σ : L ≃ₐ[F] L} (A : EffectiveSkewAut EL σ)
    {m : ℕ} (h : IsCyclicFixed F σ m) (g : List EL.Code) :
    polyVal EL (effReducedNormDet EL A m g) =
      (reducedNorm h (skewVal EL σ g)).map (algebraMap F L) := by
  have hXpow : ∀ k : ℕ, skewVal EL σ (List.replicate k EL.zero ++ [EL.one]) =
      (OreExtension.X : SkewRing σ) ^ k := fun k => by
    induction k with
    | zero => simp [skewVal_cons, skewVal_nil, EL.val_one]
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, skewVal_cons, EL.val_zero, map_zero, zero_add,
        ih, pow_succ]
  have hiter_act : ∀ (k : ℕ) (c : EL.Code),
      EL.val (iterFun A.act k c) = (σ ^ k) (EL.val c) := fun k c => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterFun, A.val_act, ih, pow_succ', AlgEquiv.mul_apply]
  have hinv_eq_pow : σ⁻¹ = σ ^ (m - 1) := by
    have hmul : σ * σ ^ (m - 1) = 1 := by
      rw [← pow_succ', show m - 1 + 1 = m by have := h.pos; omega, h.pow_eq_one]
    exact eq_inv_of_mul_eq_one_right hmul |>.symm
  have hrm_apply : ∀ (i k : Fin m),
      reducedNormMatrix h (skewVal EL σ g) i k =
        rightBasisCoeff h (skewVal EL σ g * (OreExtension.X : SkewRing σ) ^ k.val) i := by
    intro i k
    have hXk : (OreExtension.X : SkewRing σ) ^ k.val =
        ∑ j : Fin m, (OreExtension.X : SkewRing σ) ^ j.val *
          centralPolyL σ m h (if j = k then 1 else 0) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hrb : ∀ j : Fin m,
        rightBasisCoeff h ((OreExtension.X : SkewRing σ) ^ k.val) j =
          if j = k then 1 else 0 := fun j => by
      conv_lhs => rw [hXk]
      exact rightBasisCoeff_unique h _ j
    have hmul := rightBasisCoeff_mul h (skewVal EL σ g) ((OreExtension.X : SkewRing σ) ^ k.val) i
    simp only [hrb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hmul
    exact hmul.symm
  have hM_entry : ∀ i k : Fin m,
      (effectiveRatFunc EL).val (((effReducedNormMatrix EL A m g).getD i.1 []).getD k.1
        (effectiveRatFunc EL).zero) =
      algebraMap L[X] (RatFunc L) (reducedNormMatrix h (skewVal EL σ g) i k) := by
    intro i k
    have hrow : (effReducedNormMatrix EL A m g).getD i.1 [] =
        (List.range m).map fun k =>
          let gk := skewMul EL A g (List.replicate k EL.zero ++ [EL.one])
          let qMax := gk.length / m + 1
          let entryPoly : List EL.Code := (List.range qMax).map fun q =>
            iterFun A.act (i.1 * (m - 1)) (gk.getD (q * m + i.1) EL.zero)
          effectiveRatFunc_mk EL (entryPoly, polyOne EL) := by
      rw [effReducedNormMatrix, list_getD_of_lt _ _ (by simp)]
      simp only [List.getElem_map, List.getElem_range]
    rw [hrow, list_getD_of_lt _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_range, effectiveRatFunc_mk_val, polyVal_one,
      map_one, div_one]
    congr 1
    ext q
    rw [polyVal_coeff, hrm_apply, coeff_rightBasisCoeff]
    set gk := skewMul EL A g (List.replicate k.1 EL.zero ++ [EL.one])
    have hgk_val : skewVal EL σ gk = skewVal EL σ g * (OreExtension.X : SkewRing σ) ^ k.1 := by
      rw [skewVal_mul, hXpow]
    have hpow_qm : (σ⁻¹ ^ (q * m + i.1)) = σ ^ (i.1 * (m - 1)) := by
      rw [pow_add, mul_comm q m, pow_mul, inv_pow, h.pow_eq_one, inv_one, one_pow, one_mul,
        hinv_eq_pow, ← pow_mul, mul_comm]
    rw [← hgk_val, hpow_qm]
    by_cases hq : q < gk.length / m + 1
    · rw [list_getD_of_lt _ _ (by simp [hq]), List.getElem_map, List.getElem_range,
        hiter_act, skewVal_coeff]
    · rw [list_getD_of_le _ _ (by simp; omega), EL.val_zero, skewVal_coeff,
        list_getD_of_le _ _ (by
          have h1 : gk.length < (gk.length / m + 1) * m := by
            have := Nat.div_add_mod gk.length m
            have := Nat.mod_lt gk.length h.pos
            nlinarith
          have h2 : (gk.length / m + 1) * m ≤ q * m :=
            Nat.mul_le_mul_right m (not_lt.mp hq)
          omega), EL.val_zero, map_zero]
  have hdet_rf : (effectiveRatFunc EL).val
      (matDetFixed (effectiveRatFunc EL) m (effReducedNormMatrix EL A m g)) =
      algebraMap L[X] (RatFunc L) (reducedNormMatrix h (skewVal EL σ g)).det := by
    rw [val_matDetFixed]
    have hmat : (Matrix.of fun i j : Fin m =>
        (effectiveRatFunc EL).val
          (((effReducedNormMatrix EL A m g).getD i.1 []).getD j.1
            (effectiveRatFunc EL).zero)) =
        (algebraMap L[X] (RatFunc L)).mapMatrix (reducedNormMatrix h (skewVal EL σ g)) := by
      ext i j; exact hM_entry i j
    rw [hmat, ← RingHom.map_det]
  rw [map_reducedNorm]
  set d_rf := matDetFixed (effectiveRatFunc EL) m (effReducedNormMatrix EL A m g)
  set parts := effectiveRatFunc_parts EL d_rf
  have hval := effectiveRatFunc_parts_val EL d_rf
  rw [hdet_rf] at hval
  by_cases hden0 : polyVal EL parts.2 = 0
  · rw [hden0, map_zero, div_zero] at hval
    have hM0 : (reducedNormMatrix h (skewVal EL σ g)).det = 0 :=
      (RatFunc.algebraMap_injective L) (by simpa using hval.symm)
    change polyVal EL (polyDivMod EL parts.1 parts.2).1 = _
    rw [polyDivMod_fst_of_zero_right EL hden0, hM0]
  · have halg_den := RatFunc.algebraMap_ne_zero hden0
    have hmul : polyVal EL parts.1 =
        (reducedNormMatrix h (skewVal EL σ g)).det * polyVal EL parts.2 := by
      have h1 := (div_eq_iff halg_den).mp hval
      rw [← map_mul] at h1
      exact RatFunc.algebraMap_injective L h1
    have hdiv := (polyDivMod_eq_div_mod EL (a := parts.1) hden0).1
    change polyVal EL (polyDivMod EL parts.1 parts.2).1 = _
    rw [hdiv, hmul, mul_div_cancel_right₀ _ hden0]

private noncomputable def liftCoeffCheck {F L : Type*} [Field F] [Field L]
    (EF : EffectiveField F) (EL : EffectiveField L) (emb : EF.Code → EL.Code)
    (target : List EL.Code) (src : List EF.Code) : Bool :=
  (src.length == target.length) &&
    (List.range target.length).all fun i =>
      EL.eqb (emb (src.getD i EF.zero)) (target.getD i EL.zero)

private theorem effReducedNorm_dom {F L : Type*} [Field F] [Field L] [Algebra F L]
    (EF : EffectiveField F) (EL : EffectiveField L) {σ : L ≃ₐ[F] L}
    (A : EffectiveSkewAut EL σ) (emb : EF.Code → EL.Code)
    (hemb : ∀ c, EL.val (emb c) = algebraMap F L (EF.val c))
    {m : ℕ} (h : IsCyclicFixed F σ m) (g : List EL.Code) :
    ∃ src : List EF.Code,
      liftCoeffCheck EF EL emb (effReducedNormDet EL A m g) src = true := by
  let p := reducedNorm h (skewVal EL σ g)
  let src : List EF.Code :=
    (List.range (effReducedNormDet EL A m g).length).map fun i => EF.rep (p.coeff i)
  refine ⟨src, ?_⟩
  rw [liftCoeffCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨by simp [src], fun i hi => ?_⟩
  have hlt := List.mem_range.mp hi
  rw [EL.eqb_iff, list_getD_of_lt _ _
    (by simp only [src, List.length_map, List.length_range]; exact hlt)]
  simp only [src, List.getElem_map, List.getElem_range, hemb, EF.val_rep]
  have hcoeff := congrArg (fun q => q.coeff i) (effReducedNormDet_eq EL A h g)
  rw [polyVal_coeff, Polynomial.coeff_map] at hcoeff
  exact hcoeff.symm

/-- Computable reduced norm `Norm(g) ∈ F[X]` in any cyclic skew polynomial ring `L[x; σ]` with
`IsCyclicFixed F σ m`, via `matDetFixed` over `L(X)` and coefficient lifting to `F`. -/
noncomputable def effReducedNorm {F L : Type*} [Field F] [Field L] [Algebra F L]
    (EF : EffectiveField F) (EL : EffectiveField L) {σ : L ≃ₐ[F] L}
    (A : EffectiveSkewAut EL σ) (emb : EF.Code → EL.Code)
    (hemb : ∀ c, EL.val (emb c) = algebraMap F L (EF.val c))
    {m : ℕ} (h : IsCyclicFixed F σ m) (g : List EL.Code) : List EF.Code :=
  let _ : Primcodable EF.Code := EF.prim
  let _ : Primcodable EL.Code := EL.prim
  searchWitness (fun g src => liftCoeffCheck EF EL emb (effReducedNormDet EL A m g) src)
    (effReducedNorm_dom EF EL A emb hemb h) g

theorem effReducedNorm_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    (EF : EffectiveField F) (EL : EffectiveField L) {σ : L ≃ₐ[F] L}
    (A : EffectiveSkewAut EL σ) (emb : EF.Code → EL.Code)
    (hemb : ∀ c, EL.val (emb c) = algebraMap F L (EF.val c))
    {m : ℕ} (h : IsCyclicFixed F σ m) (g : List EL.Code) :
    polyVal EF (effReducedNorm EF EL A emb hemb h g) = reducedNorm h (skewVal EL σ g) := by
  let _ : Primcodable EF.Code := EF.prim
  let _ : Primcodable EL.Code := EL.prim
  have hsp : liftCoeffCheck EF EL emb (effReducedNormDet EL A m g)
      (effReducedNorm EF EL A emb hemb h g) = true :=
    searchWitness_spec _ (effReducedNorm_dom EF EL A emb hemb h) g
  rw [liftCoeffCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsp
  have hmap_eq : (polyVal EF (effReducedNorm EF EL A emb hemb h g)).map (algebraMap F L) =
      polyVal EL (effReducedNormDet EL A m g) := by
    ext i
    rw [Polynomial.coeff_map, polyVal_coeff, polyVal_coeff]
    by_cases hi : i < (effReducedNormDet EL A m g).length
    · have := hsp.2 i (List.mem_range.mpr hi)
      rw [EL.eqb_iff, hemb] at this
      exact this
    · rw [list_getD_of_le _ _ (by omega), list_getD_of_le _ _ (not_lt.mp hi),
        EF.val_zero, map_zero, EL.val_zero]
  exact Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective
    (hmap_eq.trans (effReducedNormDet_eq EL A h g))

theorem comp_effReducedNorm {F L : Type*} [Field F] [Field L] [Algebra F L]
    (EF : EffectiveField F) (EL : EffectiveField L) {σ : L ≃ₐ[F] L}
    (A : EffectiveSkewAut EL σ) (emb : EF.Code → EL.Code)
    (hemb : ∀ c, EL.val (emb c) = algebraMap F L (EF.val c))
    (hcomp_emb : @Computable EF.Code EL.Code EF.prim EL.prim emb)
    {m : ℕ} (h : IsCyclicFixed F σ m) :
    @Computable (List EL.Code) (List EF.Code)
      (@Primcodable.list _ EL.prim) (@Primcodable.list _ EF.prim)
      (effReducedNorm EF EL A emb hemb h) := by
  let _ : Primcodable EF.Code := EF.prim
  let _ : Primcodable EL.Code := EL.prim
  let _ : Primcodable (effectiveRatFunc EL).Code := (effectiveRatFunc EL).prim
  have hiter_comp : Computable₂ fun (i : ℕ) (c : EL.Code) => iterFun A.act i c := by
    have hrec : Computable fun p : EL.Code × ℕ =>
        Nat.rec (motive := fun _ => EL.Code) p.1 (fun _ ih => A.act ih) p.2 :=
      Computable.nat_rec Computable.snd Computable.fst
        (A.comp_act.comp (Computable.snd.comp Computable.snd)).to₂
    exact (hrec.comp (Computable.pair Computable.snd Computable.fst)).of_eq fun p => by
      induction p.1 with
      | zero => rfl
      | succ k ih =>
        change A.act (Nat.rec (motive := fun _ => EL.Code) p.2 (fun _ ih => A.act ih) k) =
          A.act (iterFun A.act k p.2)
        rw [ih]
  have hrep : Computable fun k : ℕ => List.replicate k EL.zero ++ [EL.one] := by
    have hr : Computable fun k : ℕ => List.replicate k EL.zero := by
      have h0 : Computable fun k : ℕ =>
          Nat.rec (motive := fun _ => List EL.Code) [] (fun _ ih => EL.zero :: ih) k :=
        Computable.nat_rec Computable.id (Computable.const ([] : List EL.Code))
          (Computable₂.comp Primrec.list_cons.to_comp (Computable.const EL.zero)
            (Computable.snd.comp Computable.snd)).to₂
      exact h0.of_eq fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          change EL.zero :: Nat.rec (motive := fun _ => List EL.Code) []
            (fun _ ih => EL.zero :: ih) k = EL.zero :: List.replicate k EL.zero
          rw [ih]
    exact Primrec.list_append.to_comp.comp hr (Computable.const ([EL.one] : List EL.Code))
  have hgk : Computable₂ fun (g : List EL.Code) (k : ℕ) =>
      skewMul EL A g (List.replicate k EL.zero ++ [EL.one]) :=
    (comp_skewMul A).comp Computable.fst (hrep.comp Computable.snd)
  have hEntry : Computable₂ fun (g : List EL.Code) (ik : ℕ × ℕ) =>
      let gk := skewMul EL A g (List.replicate ik.2 EL.zero ++ [EL.one])
      let entryPoly := (List.range (gk.length / m + 1)).map fun q =>
        iterFun A.act (ik.1 * (m - 1)) (gk.getD (q * m + ik.1) EL.zero)
      effectiveRatFunc_mk EL (entryPoly, polyOne EL) := by
    have hgk_p : Computable fun p : List EL.Code × (ℕ × ℕ) =>
        skewMul EL A p.1 (List.replicate p.2.2 EL.zero ++ [EL.one]) :=
      hgk.comp Computable.fst (Computable.snd.comp Computable.snd)
    have hpoly : Computable fun p : List EL.Code × (ℕ × ℕ) =>
        let gk := skewMul EL A p.1 (List.replicate p.2.2 EL.zero ++ [EL.one])
        (List.range (gk.length / m + 1)).map fun q =>
          iterFun A.act (p.2.1 * (m - 1)) (gk.getD (q * m + p.2.1) EL.zero) :=
      computable_list_map
        (Primrec.list_range.to_comp.comp
          (Primrec.succ.to_comp.comp
            (Primrec.nat_div.to_comp.comp
              (Primrec.list_length.to_comp.comp hgk_p) (Computable.const m))))
        (hiter_comp.comp
          (Primrec.nat_mul.to_comp.comp
            (Computable.fst.comp (Computable.snd.comp Computable.fst)) (Computable.const (m - 1)))
          ((Primrec.list_getD EL.zero).to_comp.comp
            (hgk_p.comp Computable.fst)
            (Primrec.nat_add.to_comp.comp
              (Primrec.nat_mul.to_comp.comp Computable.snd (Computable.const m))
              (Computable.fst.comp (Computable.snd.comp Computable.fst))))).to₂
    exact (comp_effectiveRatFunc_mk EL).comp
      (Computable.pair hpoly (Computable.const (polyOne EL)))
  have hRow : Computable₂ fun (g : List EL.Code) (i : ℕ) =>
      (List.range m).map fun k =>
        let gk := skewMul EL A g (List.replicate k EL.zero ++ [EL.one])
        let entryPoly := (List.range (gk.length / m + 1)).map fun q =>
          iterFun A.act (i * (m - 1)) (gk.getD (q * m + i) EL.zero)
        effectiveRatFunc_mk EL (entryPoly, polyOne EL) :=
    computable_list_map (Computable.const (List.range m))
      (hEntry.comp (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)).to₂
  have hMat : Computable (effReducedNormMatrix EL A m) :=
    (computable_list_map (Computable.const (List.range m)) hRow).of_eq fun _ => rfl
  have hDet : Computable (effReducedNormDet EL A m) := by
    have hp := (comp_effectiveRatFunc_parts EL).comp
      ((comp_matDetFixed (effectiveRatFunc EL) m).comp hMat)
    exact (Computable.fst.comp ((comp_polyDivMod EL).comp
      (Computable.fst.comp hp) (Computable.snd.comp hp))).of_eq fun _ => rfl
  refine computable_searchWitness ?_
  have hchk : Computable₂ (liftCoeffCheck EF EL emb) :=
    Primrec.and.to_comp.comp
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp Computable.snd)
        (Primrec.list_length.to_comp.comp Computable.fst))
      (computable_list_all
        (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp Computable.fst))
        (EL.comp_eqb.comp
          (hcomp_emb.comp ((Primrec.list_getD EF.zero).to_comp.comp
            (Computable.snd.comp Computable.fst) Computable.snd))
          ((Primrec.list_getD EL.zero).to_comp.comp
            (Computable.fst.comp Computable.fst) Computable.snd)).to₂)
  exact hchk.comp (hDet.comp Computable.fst) Computable.snd

private theorem polyIsZero_iff_skewVal_eq_zero {F L : Type*} [Field F] [Field L] [Algebra F L]
    {σ : L ≃ₐ[F] L} (EL : EffectiveField L) (p : List EL.Code) :
    polyIsZero EL p = true ↔ skewVal EL σ p = 0 := by
  rw [polyIsZero_iff]
  constructor
  · intro h; ext i
    rw [skewVal_coeff, OreExtension.coeff_zero, ← polyVal_coeff, h, Polynomial.coeff_zero]
  · intro h; ext i
    rw [polyVal_coeff, Polynomial.coeff_zero, ← skewVal_coeff (σ := σ), h, OreExtension.coeff_zero]

/-- Computable monic bound `monicBound h g ∈ F[X]` in any cyclic skew polynomial ring `L[x; σ]`,
computed as the minimum-degree monic divisor of `effReducedNorm g` (formed from sublists of its
monic irreducible factorization `factorF`) whose central embedding is right-divisible by `g`. -/
noncomputable def effMonicBound {F L : Type*} [Field F] [Field L] [Algebra F L]
    (EF : EffectiveField F) (EL : EffectiveField L) {σ : L ≃ₐ[F] L}
    (A : EffectiveSkewAut EL σ) (emb : EF.Code → EL.Code)
    (hemb : ∀ c, EL.val (emb c) = algebraMap F L (EF.val c))
    {m : ℕ} (h : IsCyclicFixed F σ m)
    (factorF : List EF.Code → List (List EF.Code))
    (g : List EL.Code) : List EF.Code :=
  if polyIsZero EL g then []
  else
    let normCode := effReducedNorm EF EL A emb hemb h g
    let fs := factorF normCode
    let cands := ((listSublists fs).map (polyProdList EF)).filter fun d =>
      polyIsZero EL (skewRdivRrem EL A (centralEmbedCode EF EL emb m d) g).2
    cands.foldl
      (fun best d => if polyDeg EF d < polyDeg EF best then d else best)
      (polyMonicAssociate EF normCode)

theorem effMonicBound_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    (EF : EffectiveField F) (EL : EffectiveField L) {σ : L ≃ₐ[F] L}
    (A : EffectiveSkewAut EL σ) (emb : EF.Code → EL.Code)
    (hemb : ∀ c, EL.val (emb c) = algebraMap F L (EF.val c))
    {m : ℕ} (h : IsCyclicFixed F σ m)
    (factorF : List EF.Code → List (List EF.Code))
    (hfactorF : ∀ p, polyVal EF p ≠ 0 →
      (∀ q ∈ factorF p, (polyVal EF q).Monic ∧ Irreducible (polyVal EF q)) ∧
      Polynomial.C (polyVal EF p).leadingCoeff * ((factorF p).map (polyVal EF)).prod =
        polyVal EF p)
    {g : List EL.Code} (hne : skewVal EL σ g ≠ 0) :
    polyVal EF (effMonicBound EF EL A emb hemb h factorF g) = monicBound h (skewVal EL σ g) := by
  unfold effMonicBound
  have hg0 : polyIsZero EL g = false :=
    Bool.eq_false_iff.mpr fun hz => hne ((polyIsZero_iff_skewVal_eq_zero (σ := σ) EL g).mp hz)
  simp only [hg0, Bool.false_eq_true, ↓reduceIte]
  set normCode := effReducedNorm EF EL A emb hemb h g
  have hN_eq : polyVal EF normCode = reducedNorm h (skewVal EL σ g) :=
    effReducedNorm_eq EF EL A emb hemb h g
  have hN_ne : polyVal EF normCode ≠ 0 := hN_eq.symm ▸ reducedNorm_ne_zero h hne
  obtain ⟨hfs_all, hfs_prod⟩ := hfactorF normCode hN_ne
  set fs := factorF normCode
  set cands := ((listSublists fs).map (polyProdList EF)).filter fun d =>
    polyIsZero EL (skewRdivRrem EL A (centralEmbedCode EF EL emb m d) g).2
  -- Every candidate in `cands` is monic and has `g ∣_R centralEmbed d`
  have hcand_spec : ∀ d ∈ cands,
      (polyVal EF d).Monic ∧
        IsRightDvd (skewVal EL σ g) (centralEmbed σ m (polyVal EF d)) := by
    intro d hd
    rw [List.mem_filter, List.mem_map] at hd
    rcases hd with ⟨⟨s, hs_sub, rfl⟩, hrem0⟩
    rw [mem_listSublists] at hs_sub
    refine ⟨?_, ?_⟩
    · rw [polyVal_prodList]
      exact list_prod_monic fun r hr => by
        rw [List.mem_map] at hr
        rcases hr with ⟨q, hq, rfl⟩
        exact (hfs_all q (hs_sub.subset hq)).1
    · rw [polyIsZero_iff_skewVal_eq_zero (σ := σ), (skewRdivRrem_eq A hne).2,
        skewVal_centralEmbedCode h.pos EF EL emb hemb,
        rrem_eq_zero_iff_isRightDvd _ hne] at hrem0
      exact hrem0
  -- The initial accumulator `polyMonicAssociate EF normCode` is monic and right-divisible by `g`
  have hinit_spec : (polyVal EF (polyMonicAssociate EF normCode)).Monic ∧
      IsRightDvd (skewVal EL σ g)
        (centralEmbed σ m (polyVal EF (polyMonicAssociate EF normCode))) := by
    obtain ⟨hassoc, hM⟩ := polyVal_monicAssociate EF hN_ne
    refine ⟨hM, ?_⟩
    rw [hassoc, map_mul, hN_eq]
    rcases exists_mul_eq_centralEmbed_reducedNorm h (skewVal EL σ g) with ⟨u, hu⟩
    exact isRightDvd_iff.mpr ⟨centralEmbed σ m _ * u, by rw [mul_assoc, hu]⟩
  -- Generic invariant of `foldl` minimizing `polyDeg EF`
  have hfold_spec : ∀ (l : List (List EF.Code)) (acc : List EF.Code),
      (∀ d ∈ l, (polyVal EF d).Monic ∧
        IsRightDvd (skewVal EL σ g) (centralEmbed σ m (polyVal EF d))) →
      ((polyVal EF acc).Monic ∧
        IsRightDvd (skewVal EL σ g) (centralEmbed σ m (polyVal EF acc))) →
      let res := l.foldl (fun best d => if polyDeg EF d < polyDeg EF best then d else best) acc
      (polyVal EF res).Monic ∧
        IsRightDvd (skewVal EL σ g) (centralEmbed σ m (polyVal EF res)) ∧
        polyDeg EF res ≤ polyDeg EF acc ∧
        ∀ d ∈ l, polyDeg EF res ≤ polyDeg EF d := by
    intro l
    induction l with
    | nil =>
      intro acc _ hacc
      exact ⟨hacc.1, hacc.2, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons d t ih =>
      intro acc hl hacc
      dsimp only [List.foldl_cons]
      have hd_sp := hl d List.mem_cons_self
      have ht_sp : ∀ x ∈ t, (polyVal EF x).Monic ∧
          IsRightDvd (skewVal EL σ g) (centralEmbed σ m (polyVal EF x)) :=
        fun x hx => hl x (List.mem_cons_of_mem _ hx)
      by_cases hlt : polyDeg EF d < polyDeg EF acc
      · simp only [hlt, ↓reduceIte]
        obtain ⟨hM, hdvd, hle_d, hle_t⟩ := ih d ht_sp hd_sp
        refine ⟨hM, hdvd, le_trans hle_d (le_of_lt hlt), fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hle_d
        · exact hle_t x hxt
      · simp only [hlt, ↓reduceIte]
        obtain ⟨hM, hdvd, hle_acc, hle_t⟩ := ih acc ht_sp hacc
        refine ⟨hM, hdvd, hle_acc, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · omega
        · exact hle_t x hxt
  obtain ⟨hres_M, hres_dvd, _, hres_min⟩ :=
    hfold_spec cands (polyMonicAssociate EF normCode) hcand_spec hinit_spec
  set res := cands.foldl
    (fun best d => if polyDeg EF d < polyDeg EF best then d else best)
    (polyMonicAssociate EF normCode)
  -- Show `monicBound h (skewVal EL σ g)` appears among `cands`!
  have hmb_dvd_prod : monicBound h (skewVal EL σ g) ∣ (fs.map (polyVal EF)).prod := by
    have hd1 : monicBound h (skewVal EL σ g) ∣ polyVal EF normCode :=
      hN_eq.symm ▸ monicBound_dvd_reducedNorm h hne
    rcases hd1 with ⟨q, hq⟩
    refine ⟨Polynomial.C (polyVal EF normCode).leadingCoeff⁻¹ * q, ?_⟩
    have hlc_ne := Polynomial.leadingCoeff_ne_zero.mpr hN_ne
    calc (fs.map (polyVal EF)).prod
        = Polynomial.C (polyVal EF normCode).leadingCoeff⁻¹ *
            (Polynomial.C (polyVal EF normCode).leadingCoeff * (fs.map (polyVal EF)).prod) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlc_ne, map_one, one_mul]
      _ = Polynomial.C (polyVal EF normCode).leadingCoeff⁻¹ * polyVal EF normCode := by
          rw [hfs_prod]
      _ = monicBound h (skewVal EL σ g) *
            (Polynomial.C (polyVal EF normCode).leadingCoeff⁻¹ * q) := by
          rw [hq]; ring
  obtain ⟨s, hs_sub, hs_eq⟩ := monic_dvd_eq_sublist_prod
    (fun r hr => by
      rw [List.mem_map] at hr; rcases hr with ⟨q, hq, rfl⟩; exact hfs_all q hq)
    (monicBound_monic h hne) hmb_dvd_prod
  obtain ⟨sc, hsc_sub, hsc_map⟩ := list_sublist_map_lift (polyVal EF) hs_sub
  have hsc_val : polyVal EF (polyProdList EF sc) = monicBound h (skewVal EL σ g) := by
    rw [polyVal_prodList, hsc_map, ← hs_eq]
  have hsc_mem : polyProdList EF sc ∈ cands := by
    rw [List.mem_filter, List.mem_map]
    refine ⟨⟨sc, mem_listSublists.mpr hsc_sub, rfl⟩, ?_⟩
    rw [polyIsZero_iff_skewVal_eq_zero (σ := σ), (skewRdivRrem_eq A hne).2,
      skewVal_centralEmbedCode h.pos EF EL emb hemb, hsc_val,
      rrem_eq_zero_iff_isRightDvd _ hne]
    exact monicBound_isRightDvd h (skewVal EL σ g)
  have hdeg_le : (polyVal EF res).natDegree ≤ (monicBound h (skewVal EL σ g)).natDegree := by
    have := hres_min (polyProdList EF sc) hsc_mem
    rwa [polyDeg_eq_natDegree, polyDeg_eq_natDegree, hsc_val] at this
  have hdvd_res : monicBound h (skewVal EL σ g) ∣ polyVal EF res :=
    monicBound_dvd_of_central_isRightDvd h hne hres_dvd
  rcases hdvd_res with ⟨q, hq⟩
  have hq0 : q ≠ 0 := fun hz => hres_M.ne_zero (by rw [hq, hz, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul (monicBound_ne_zero h hne) hq0] at this
    omega
  have hq_u : IsUnit q := Polynomial.isUnit_iff_degree_eq_zero.mpr
    (by rw [Polynomial.degree_eq_natDegree hq0, hq_deg]; rfl)
  exact Polynomial.eq_of_monic_of_associated hres_M (monicBound_monic h hne)
    (Associated.symm ⟨hq_u.unit, hq.symm⟩)

private theorem comp_effMonicBound_fold_aux {C : Type} [Primcodable C]
    (degL : List C → ℕ) (hdeg : Computable degL) :
    Computable₂ (fun (l : List (List C)) (acc : List C) =>
      l.foldl (fun best d => if degL d < degL best then d else best) acc) := by
  have hstep : Computable₂ fun (_ : List (List C) × List C) (bd : List C × List C) =>
      cond (decide (degL bd.2 < degL bd.1)) bd.2 bd.1 :=
    Computable.cond
      (Primrec.nat_lt.decide.to_comp.comp
        (hdeg.comp (Computable.snd.comp Computable.snd))
        (hdeg.comp (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.snd)
  exact (computable_list_foldl Computable.fst Computable.snd hstep).of_eq fun p => by
    congr 1; funext best d; simp [Bool.cond_eq_ite]

theorem comp_effMonicBound {F L : Type*} [Field F] [Field L] [Algebra F L]
    (EF : EffectiveField F) (EL : EffectiveField L) {σ : L ≃ₐ[F] L}
    (A : EffectiveSkewAut EL σ) (emb : EF.Code → EL.Code)
    (hemb : ∀ c, EL.val (emb c) = algebraMap F L (EF.val c))
    (hcomp_emb : @Computable EF.Code EL.Code EF.prim EL.prim emb)
    {m : ℕ} (h : IsCyclicFixed F σ m)
    (factorF : List EF.Code → List (List EF.Code))
    (hcomp_factorF : @Computable (List EF.Code) (List (List EF.Code))
      (@Primcodable.list _ EF.prim) (@Primcodable.list _ (@Primcodable.list _ EF.prim)) factorF) :
    @Computable (List EL.Code) (List EF.Code)
      (@Primcodable.list _ EL.prim) (@Primcodable.list _ EF.prim)
      (effMonicBound EF EL A emb hemb h factorF) := by
  let _ : Primcodable EF.Code := EF.prim
  let _ : Primcodable EL.Code := EL.prim
  have hnorm := comp_effReducedNorm EF EL A emb hemb hcomp_emb h
  have hfs := hcomp_factorF.comp hnorm
  have hprods : Computable fun g : List EL.Code =>
      (listSublists (factorF (effReducedNorm EF EL A emb hemb h g))).map (polyProdList EF) :=
    computable_list_map (comp_listSublists.comp hfs)
      ((comp_polyProdList EF).comp Computable.snd).to₂
  have hcands : Computable fun g : List EL.Code =>
      ((listSublists (factorF (effReducedNorm EF EL A emb hemb h g))).map (polyProdList EF)).filter
        fun d => polyIsZero EL (skewRdivRrem EL A (centralEmbedCode EF EL emb m d) g).2 :=
    computable_list_filter hprods
      ((comp_polyIsZero EL).comp
        (Computable.snd.comp
          ((comp_skewRdivRrem A).comp
            ((comp_centralEmbedCode EF EL emb hcomp_emb m).comp Computable.snd)
            Computable.fst))).to₂
  have hfold := (@comp_effMonicBound_fold_aux EF.Code EF.prim (polyDeg EF) (comp_polyDeg EF)).comp
    hcands ((comp_polyMonicAssociate EF).comp hnorm)
  have hres := Computable.cond (comp_polyIsZero EL)
    (Computable.const ([] : List EF.Code)) hfold
  exact hres.of_eq fun g => by simp [effMonicBound, Bool.cond_eq_ite]

end EffectiveNormAndBound

end Papers.arxiv_2607_02751
