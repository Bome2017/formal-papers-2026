module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dudenhefner, "Mechanized
   Undecidability of Higher-order beta-Matching (Extended Version)", arXiv:2602.02091,
   https://arxiv.org/abs/2602.02091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2602_02091.FiniteModel
public import Papers.arxiv_2602_02091.HOMUndec
public import Papers.arxiv_2602_02091.IntersectionTypes
import Papers.arxiv_2602_02091.TermCoding

/-!
# Uniform Characterization of Rewriting, Matching, Inhabitation, and $\lambda$-Definability

This module completes Proposition `prop:uniform` from Section 5 of `arXiv:2602.02091`
(`main.tex` L968–984), establishing the equivalence `SSTS01 R ↔ PartialLambdaDefinable
(uniformFiniteFun R)` and the 4-way TFAE connecting:

1. Problem $\mathbf{0}^+ \Rightarrow^* \mathbf{1}^+$ (`SSTS01 R`),
2. Higher-order $\beta$-matching (`HOMbeta (homInstance R)`),
3. Intersection type inhabitation (`ITyInhabited (uniformITy R)`), and
4. Finite-model $\lambda$-definability (`PartialLambdaDefinable (uniformFiniteFun R)`),

together with positive and negative joint non-vacuity witnesses on `exampleSSTS` and
`exampleNegSSTS`.

## Main results

* `Papers.arxiv_2602_02091.ssts01_iff_lambdaDefinable`: `(1) ↔ (4)` of Proposition `prop:uniform`.
* `Papers.arxiv_2602_02091.uniform_tfae`: full 4-way TFAE of Proposition `prop:uniform`.
* `Papers.arxiv_2602_02091.uniform_exampleSSTS`, `uniform_exampleNegSSTS`: positive and negative
  joint non-vacuity witnesses across all four characterizations.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Semantic Soundness under `inputG R` -/

private lemma isNormal_fvar (x : ℕ) : IsNormal (fvar x) := by
  rintro ⟨_, hs⟩; cases hs with | base hb => cases hb

private lemma isNormal_multiApp_fvar {y : ℕ} {args : List LTerm} (hargs : ∀ t ∈ args, IsNormal t) :
    IsNormal (multiApp (fvar y) args) := by
  rintro ⟨N, hs⟩
  obtain ⟨_, _, ⟨i, hi, hstep, _⟩, _⟩ := betaStep_neutral_multiApp_inv hs
  exact hargs args[i] (List.getElem_mem hi) ⟨_, hstep⟩

private abbrev semEnvG (R : SSTS) (m t : ℕ) : SemEnv (Fin (maxSymbol R + 5)) :=
  semEnvFromInput (inputG R (dBullet (maxSymbol R)))
    (fun j ↦ semDelta (maxSymbol R)
      ⟨posSym (maxSymbol R) j t, posSym_lt (maxSymbol_pos R) j t⟩) m

private lemma semEnvG_one_0 (R : SSTS) :
    semEnvG R 1 0 = semEnvFromInput (inputG R (dBullet (maxSymbol R)))
      (fun _ ↦ (inputG R (dBullet (maxSymbol R))).p0Val) 1 := by
  refine semEnvFromInput_congr rfl rfl rfl rfl fun j hj ↦ ?_
  have hj0 : j = 0 := by omega
  subst hj0
  rw [inputG_p0Val]; rfl

private lemma semEnvG_one_1 (R : SSTS) :
    semEnvG R 1 1 = semEnvFromInput (inputG R (dOne (maxSymbol R)))
      (fun _ ↦ (inputG R (dOne (maxSymbol R))).p0Val) 1 := by
  refine semEnvFromInput_congr
    (funext fun k ↦ by rw [inputG_rVals, inputG_rVals])
    (by rw [inputG_z0Val, inputG_z0Val]) (by rw [inputG_z1Val, inputG_z1Val])
    (by rw [inputG_zStarVal, inputG_zStarVal]) fun j hj ↦ ?_
  have hj0 : j = 0 := by omega
  subst hj0
  rw [inputG_p0Val]; rfl

private lemma semEnvG_one_2 (R : SSTS) :
    semEnvG R 1 2 = semEnvFromInput (inputG R (dZero (maxSymbol R)))
      (fun _ ↦ (inputG R (dZero (maxSymbol R))).p0Val) 1 := by
  refine semEnvFromInput_congr
    (funext fun k ↦ by rw [inputG_rVals, inputG_rVals])
    (by rw [inputG_z0Val, inputG_z0Val]) (by rw [inputG_z1Val, inputG_z1Val])
    (by rw [inputG_zStarVal, inputG_zStarVal]) fun j hj ↦ ?_
  have hj0 : j = 0 := by omega
  subst hj0
  rw [inputG_p0Val]; rfl

private lemma semEnvG_update_bullet {R : SSTS} {m t : ℕ} (ht : t ≤ m) :
    Function.update (semEnvG R m t) (varP m)
      (some ⟨tyP iota, semDelta (maxSymbol R) (dBullet (maxSymbol R))⟩) =
    semEnvG R (m + 1) t := by
  rw [semEnvG, semEnvFromInput_update_varP]
  refine semEnvFromInput_congr rfl rfl rfl rfl fun j hj ↦ ?_
  by_cases hjm : j = m
  · subst hjm; simp only [Function.update_self]; congr 1; apply Fin.ext
    simp [posSym_bullet (j := j) (t := t) (by omega) (by omega)]
  · simp [Function.update_of_ne hjm]

private lemma semEnvG_update_zero {R : SSTS} {m : ℕ} :
    Function.update (semEnvG R m 0) (varP m)
      (some ⟨tyP iota, semDelta (maxSymbol R) (dZero (maxSymbol R))⟩) =
    semEnvG R (m + 1) (m + 2) := by
  rw [semEnvG, semEnvFromInput_update_varP]
  refine semEnvFromInput_congr rfl rfl rfl rfl fun j hj ↦ ?_
  by_cases hjm : j = m
  · subst hjm; simp only [Function.update_self]; congr 1; apply Fin.ext
    simp [posSym_hit_zero rfl]
  · simp only [Function.update_of_ne hjm]; congr 1; apply Fin.ext
    simp [posSym_zero, posSym_bullet (j := j) (t := m + 2) (by omega) (by omega)]

private lemma semEnvG_update_one {R : SSTS} {m : ℕ} :
    Function.update (semEnvG R m (m + 1)) (varP m)
      (some ⟨tyP iota, semDelta (maxSymbol R) (dOne (maxSymbol R))⟩) =
    semEnvG R (m + 1) (m + 1) := by
  rw [semEnvG, semEnvFromInput_update_varP]
  refine semEnvFromInput_congr rfl rfl rfl rfl fun j hj ↦ ?_
  by_cases hjm : j = m
  · subst hjm; simp only [Function.update_self]; congr 1; apply Fin.ext
    simp [posSym_hit_one rfl]
  · simp [Function.update_of_ne hjm]

private lemma semG_rule_step {R : SSTS} {m k j : ℕ} {N' : LTerm}
    (hk : k < R.length) (hjm : j < m)
    {a : Fin (m + 1) → ℕ} (ha : ∀ i, a i ≤ maxSymbol R)
    (hinv0 : ∃ u : Fin (maxSymbol R + 5),
      Denotes (Fin (maxSymbol R + 5)) (semEnvG R m 0) N' iota u ∧
      1 = evalGR (maxSymbol R) R[k] (posSym (maxSymbol R) j 0) u.1)
    (hinv : ∀ i : Fin (m + 1),
      ∃ u : Fin (maxSymbol R + 5),
        Denotes (Fin (maxSymbol R + 5)) (semEnvG R m (i.1 + 1)) N' iota u ∧
        a i = evalGR (maxSymbol R) R[k] (posSym (maxSymbol R) j (i.1 + 1)) u.1)
    (ih : ∀ b : Fin (m + 1) → ℕ, (hb : ∀ i, b i ≤ maxSymbol R) →
      Denotes (Fin (maxSymbol R + 5)) (semEnvG R m 0) N' iota (dOne (maxSymbol R)) →
      (∀ i : Fin (m + 1),
        Denotes (Fin (maxSymbol R + 5)) (semEnvG R m (i.1 + 1)) N' iota
          ⟨b i, by have := hb i; omega⟩) →
      SSTSRewrites R (List.ofFn b) (List.replicate (m + 1) 1)) :
    SSTSRewrites R (List.ofFn a) (List.replicate (m + 1) 1) := by
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  have hs := sym_order (maxSymbol R)
  have hbd := rule_le_maxSymbol (List.getElem_mem hk)
  obtain ⟨u0, hu0_den, hu0_eq⟩ := hinv0
  have hu0_1 : u0 = dOne (maxSymbol R) := by
    apply Fin.ext
    rw [posSym_zero, evalGR_bullet] at hu0_eq
    simpa using hu0_eq.symm
  subst hu0_1
  have haj : a ⟨j, by omega⟩ = R[k].a ∧
      ∃ uj, Denotes (Fin (maxSymbol R + 5)) (semEnvG R m (j + 1)) N' iota uj ∧
        uj.1 = R[k].c := by
    obtain ⟨u, hu_den, hu_eq⟩ := hinv ⟨j, by omega⟩
    rw [posSym_hit_one rfl, evalGR_one] at hu_eq
    split_ifs at hu_eq with hc
    · exact ⟨hu_eq, u, hu_den, hc⟩
    · have := ha ⟨j, by omega⟩; omega
  have haj1 : a ⟨j + 1, by omega⟩ = R[k].b ∧
      ∃ uj1, Denotes (Fin (maxSymbol R + 5)) (semEnvG R m (j + 1 + 1)) N' iota uj1 ∧
        uj1.1 = R[k].d := by
    obtain ⟨u, hu_den, hu_eq⟩ := hinv ⟨j + 1, by omega⟩
    rw [posSym_hit_zero rfl, evalGR_zero] at hu_eq
    split_ifs at hu_eq with hd
    · exact ⟨hu_eq, u, hu_den, hd⟩
    · have := ha ⟨j + 1, by omega⟩; omega
  let b : Fin (m + 1) → ℕ := fun i ↦
    if i.1 = j then R[k].c else if i.1 = j + 1 then R[k].d else a i
  have hb_le : ∀ i : Fin (m + 1), b i ≤ maxSymbol R := fun i ↦ by
    simp only [b]; split_ifs <;> first | exact ha i | omega
  have hb_den : ∀ i : Fin (m + 1),
      Denotes (Fin (maxSymbol R + 5)) (semEnvG R m (i.1 + 1)) N' iota
        ⟨b i, by have := hb_le i; omega⟩ := by
    intro i
    by_cases h1 : i.1 = j
    · obtain ⟨uj, huj_den, huj_eq⟩ := haj.2
      have hfin : (⟨b i, by have := hb_le i; omega⟩ : Fin (maxSymbol R + 5)) = uj := by
        apply Fin.ext; simp [b, h1, huj_eq]
      rw [hfin, h1]; exact huj_den
    · by_cases h2 : i.1 = j + 1
      · obtain ⟨uj1, huj1_den, huj1_eq⟩ := haj1.2
        have hfin : (⟨b i, by have := hb_le i; omega⟩ : Fin (maxSymbol R + 5)) = uj1 := by
          apply Fin.ext; simp [b, h2, huj1_eq]
        rw [hfin, h2]; exact huj1_den
      · obtain ⟨u, hu_den, hu_eq⟩ := hinv i
        rw [posSym_bullet (by omega) (by omega), evalGR_bullet] at hu_eq
        have hfin : (⟨b i, by have := hb_le i; omega⟩ : Fin (maxSymbol R + 5)) = u := by
          apply Fin.ext; simp [b, h1, h2, hu_eq]
        rwa [hfin]
  have hstep : SSTSStep R (List.ofFn a) (List.ofFn b) := by
    rw [sstsStep_iff_index]
    refine ⟨by simp, R[k], List.getElem_mem hk, j, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem (by simp; omega)]; simp only [List.getElem_ofFn, haj.1]
    · rw [List.getElem?_eq_getElem (by simp; omega)]; simp only [List.getElem_ofFn, haj1.1]
    · rw [List.getElem?_eq_getElem (by simp; omega)]; simp only [List.getElem_ofFn, b, ↓reduceIte]
    · rw [List.getElem?_eq_getElem (by simp; omega)]
      simp only [List.getElem_ofFn, b, show j + 1 ≠ j by omega, ↓reduceIte]
    · intro i hne1 hne2
      by_cases hlt : i < m + 1
      · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
        simp only [List.getElem_ofFn, b, hne1, hne2, ↓reduceIte]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  exact Relation.ReflTransGen.head hstep (ih b hb_le hu0_den hb_den)

private lemma semG_inQ_sound {R : SSTS} {m : ℕ} {N : LTerm} (hQ : InQ R.length m N) :
    ∀ a : Fin (m + 1) → ℕ, (ha : ∀ i, a i ≤ maxSymbol R) →
      Denotes (Fin (maxSymbol R + 5)) (semEnvG R m 0) N iota (dOne (maxSymbol R)) →
      (∀ i : Fin (m + 1),
        Denotes (Fin (maxSymbol R + 5)) (semEnvG R m (i.1 + 1)) N iota
          ⟨a i, by have := ha i; omega⟩) →
      SSTSRewrites R (List.ofFn a) (List.replicate (m + 1) 1) := by
  induction hQ with
  | z1 =>
    intro a ha _ hi
    have hall : List.ofFn a = List.replicate (m + 1) 1 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 _
        simp only [List.length_ofFn] at hi1
        have hdi := hi ⟨i, hi1⟩
        cases hdi with | fvar hlu =>
          rw [semEnvG, semEnvFromInput_varZ1] at hlu
          have hv := eq_of_heq (Sigma.mk.inj (Option.some.inj hlu)).2
          have h1 : a ⟨i, hi1⟩ = 1 := by
            have := congrArg Fin.val hv; simpa [inputG_z1Val] using this.symm
          simp only [List.getElem_ofFn, List.getElem_replicate, h1]
    rw [hall]
  | @rule_p k j N' hk hjm hN' ih =>
    intro a ha h0 hi
    have hinv : ∀ t (v : Fin (maxSymbol R + 5)),
        Denotes (Fin (maxSymbol R + 5)) (semEnvG R m t)
          (.app (.app (fvar (varR k)) (fvar (varP j))) N') iota v →
        ∃ u : Fin (maxSymbol R + 5),
          Denotes (Fin (maxSymbol R + 5)) (semEnvG R m t) N' iota u ∧
          v.1 = evalGR (maxSymbol R) R[k] (posSym (maxSymbol R) j t) u.1 := by
      intro t v hd
      cases hd with | @app _ _ _ _ _ _ u h1 hN'd => cases h1 with | app hR hP =>
        cases hR with | fvar hluR =>
          rw [semEnvG, semEnvFromInput_varR hk] at hluR
          injection (Option.some.inj hluR) with htyR hvalR
          injection htyR with hs1 hr; injection hr with hs2 _
          subst hs1; subst hs2; have hfR := eq_of_heq hvalR; subst hfR
          cases hP with | fvar hluP =>
            rw [semEnvG, semEnvFromInput_varP hjm] at hluP
            have hfP := eq_of_heq (Sigma.mk.inj (Option.some.inj hluP)).2; subst hfP
            refine ⟨u, hN'd, ?_⟩
            have h := semGR_val (rule_le_maxSymbol (List.getElem_mem hk)).1
              (rule_le_maxSymbol (List.getElem_mem hk)).2.1
              (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) j t, posSym_lt (maxSymbol_pos R) j t⟩)
              u
            rw [inputG_rVals]
            simpa using h
    exact semG_rule_step hk hjm ha (hinv 0 _ h0) (fun i ↦ hinv (i.1 + 1) _ (hi i)) ih
  | @rule_eta k j N' hk hjm hN' ih =>
    intro a ha h0 hi
    have hinv : ∀ t (v : Fin (maxSymbol R + 5)),
        Denotes (Fin (maxSymbol R + 5)) (semEnvG R m t)
          (.app (.app (fvar (varR k)) (Term.abs (.app (fvar (varP j)) (.bvar 0)))) N') iota v →
        ∃ u : Fin (maxSymbol R + 5),
          Denotes (Fin (maxSymbol R + 5)) (semEnvG R m t) N' iota u ∧
          v.1 = evalGR (maxSymbol R) R[k] (posSym (maxSymbol R) j t) u.1 := by
      intro t v hd
      cases hd with | @app _ _ _ _ _ _ u h1 hN'd => cases h1 with | @app _ _ _ _ _ _ fP hR hP =>
        cases hR with | fvar hluR =>
          rw [semEnvG, semEnvFromInput_varR hk] at hluR
          injection (Option.some.inj hluR) with htyR hvalR
          injection htyR with hs1 hr; injection hr with hs2 _
          subst hs1; subst hs2; have hfR := eq_of_heq hvalR; subst hfR
          have hfP_top : ∀ (fP : FullModel (Fin (maxSymbol R + 5)) (tyP iota)),
              Denotes (Fin (maxSymbol R + 5)) (semEnvG R m t)
                (Term.abs (.app (fvar (varP j)) (.bvar 0))) (tyP iota) fP →
              fP (dTop (maxSymbol R)) =
                ⟨posSym (maxSymbol R) j t, posSym_lt (maxSymbol_pos R) j t⟩ := by
            intro fP hP'
            cases hP' with | abs L hf =>
              obtain ⟨w, hw⟩ := HasFresh.fresh_exists (L ∪ {varP j})
              have hwL : w ∉ L := fun hc ↦ hw (Finset.mem_union_left _ hc)
              have hwj : w ≠ varP j := fun hc ↦ hw (Finset.mem_union_right _ (by simp [hc]))
              have hfw := hf w hwL (dTop (maxSymbol R))
              simp only [open', openRec_app, openRec_fvar, openRec_bvar, ↓reduceIte] at hfw
              have hP_den : Denotes (Fin (maxSymbol R + 5))
                  (Function.update (semEnvG R m t) w (some ⟨iota, dTop (maxSymbol R)⟩))
                  (fvar (varP j)) (tyP iota)
                  (semDelta (maxSymbol R)
                    ⟨posSym (maxSymbol R) j t, posSym_lt (maxSymbol_pos R) j t⟩) :=
                Denotes.fvar (by
                  rw [Function.update_of_ne hwj.symm, semEnvG, semEnvFromInput_varP hjm])
              have hW_den : Denotes (Fin (maxSymbol R + 5))
                  (Function.update (semEnvG R m t) w (some ⟨iota, dTop (maxSymbol R)⟩))
                  (fvar w) iota (dTop (maxSymbol R)) :=
                Denotes.fvar (by simp)
              have hApp := Denotes.app hP_den hW_den
              have hden_val : Denotes (Fin (maxSymbol R + 5))
                  (Function.update (semEnvG R m t) w (some ⟨iota, dTop (maxSymbol R)⟩))
                  (.app (fvar (varP j)) (fvar w)) iota
                  ⟨posSym (maxSymbol R) j t, posSym_lt (maxSymbol_pos R) j t⟩ := by
                simpa using hApp
              exact denotes_unique_of_normal
                (LC.app (LC.fvar _) (LC.fvar _))
                (isNormal_multiApp_fvar (y := varP j) (args := [fvar w]) (fun _ ht ↦ by
                  simp only [List.mem_singleton] at ht; subst ht; exact isNormal_fvar w))
                hfw hden_val
          refine ⟨u, hN'd, ?_⟩
          have h := semGR_val (rule_le_maxSymbol (List.getElem_mem hk)).1
            (rule_le_maxSymbol (List.getElem_mem hk)).2.1 fP u
          rw [inputG_rVals]
          simpa [hfP_top fP hP] using h
    exact semG_rule_step hk hjm ha (hinv 0 _ h0) (fun i ↦ hinv (i.1 + 1) _ (hi i)) ih

private lemma semG_inR_sound {R : SSTS} {m : ℕ} {M : LTerm} (hR : InR R.length m M) :
    0 < m →
    Denotes (Fin (maxSymbol R + 5)) (semEnvG R m 0) M iota (dDollar (maxSymbol R)) →
    (∀ i : ℕ, 1 ≤ i → i ≤ m →
      Denotes (Fin (maxSymbol R + 5)) (semEnvG R m i) M iota (dZero (maxSymbol R))) →
    Denotes (Fin (maxSymbol R + 5)) (semEnvG R m (m + 1)) M iota (dOne (maxSymbol R)) →
    SSTS01 R := by
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  induction hR with
  | @z0 m A N hQ =>
    intro hm h0 hmid hlast
    have hinv : ∀ t (v : Fin (maxSymbol R + 5)),
        Denotes (Fin (maxSymbol R + 5)) (semEnvG R m t) (.app (.app (fvar varZ0) A) N) iota v →
        ∃ (h : FullModel (Fin (maxSymbol R + 5)) (tyP iota)) (u : Fin (maxSymbol R + 5)),
          Denotes (Fin (maxSymbol R + 5)) (semEnvG R m t) N iota u ∧
          v.1 = evalG0 (maxSymbol R) (h (dTop (maxSymbol R))).1 u.1 := by
      intro t v hd
      cases hd with | app h1 hNd => cases h1 with | app hZ0 _ =>
        cases hZ0 with | fvar hlu =>
          rw [semEnvG, semEnvFromInput_varZ0] at hlu
          injection (Option.some.inj hlu) with hty hval
          injection hty with h1' hrest; injection hrest with h2' _
          subst h1'; subst h2'; have hf := eq_of_heq hval; subst hf
          exact ⟨_, _, hNd, rfl⟩
    obtain ⟨_, u0, hu0_den, hu0_eq⟩ := hinv 0 _ h0
    have hu0_1 : u0 = dOne (maxSymbol R) := Fin.ext (evalG0_eq_dollar_inv hK1 hu0_eq.symm)
    subst hu0_1
    have hNi : ∀ i : Fin (m + 1),
        Denotes (Fin (maxSymbol R + 5)) (semEnvG R m (i.1 + 1)) N iota (dZero (maxSymbol R)) := by
      intro i
      by_cases hlt : i.1 < m
      · obtain ⟨_, ui, hui_den, hui_eq⟩ := hinv (i.1 + 1) _ (hmid (i.1 + 1) (by omega) (by omega))
        have hui_0 : ui = dZero (maxSymbol R) := Fin.ext (evalG0_eq_zero_inv hui_eq.symm)
        rwa [← hui_0]
      · have him : i.1 = m := by omega
        rw [him]
        obtain ⟨_, ul, hul_den, hul_eq⟩ := hinv (m + 1) _ hlast
        have hul_0 : ul = dZero (maxSymbol R) := Fin.ext (evalG0_eq_one_inv hK1 hul_eq.symm)
        rwa [← hul_0]
    have hrew := semG_inQ_sound hQ (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _) hu0_den hNi
    have hrep0 : List.ofFn (fun _ : Fin (m + 1) ↦ (0 : ℕ)) = List.replicate (m + 1) 0 := by
      simp [List.ofFn_const, List.replicate_succ]
    rw [hrep0] at hrew
    exact (ssts01_iff_exists_pos_succ R).mpr ⟨m, hm, hrew⟩
  | @zStar m A B hfresh hB ih =>
    intro hm h0 hmid hlast
    have hinv : ∀ t (v : Fin (maxSymbol R + 5)),
        Denotes (Fin (maxSymbol R + 5)) (semEnvG R m t)
          (.app (.app (fvar varZStar) A) B.abs) iota v →
        ∃ (h : FullModel (Fin (maxSymbol R + 5)) (tyP iota))
          (g : FullModel (Fin (maxSymbol R + 5)) (tyP iota) → Fin (maxSymbol R + 5)),
          Denotes (Fin (maxSymbol R + 5)) (semEnvG R m t) B.abs (tyP iota ⤳ iota) g ∧
          v.1 = evalGStar (maxSymbol R) (h (dTop (maxSymbol R))).1
            (g (semDelta (maxSymbol R) (dBullet (maxSymbol R)))).1
            (g (semDelta (maxSymbol R) (dZero (maxSymbol R)))).1
            (g (semDelta (maxSymbol R) (dOne (maxSymbol R)))).1 := by
      intro t v hd
      cases hd with | app h1 hBd => cases h1 with | app hZ _ =>
        cases hZ with | fvar hlu =>
          rw [semEnvG, semEnvFromInput_varZStar] at hlu
          injection (Option.some.inj hlu) with hty hval
          injection hty with h1' hrest; injection hrest with h2' _
          subst h1'; subst h2'; have hf := eq_of_heq hval; subst hf
          exact ⟨_, _, hBd, rfl⟩
    obtain ⟨_, g0, hg0_den, hg0_eq⟩ := hinv 0 _ h0
    have hg0_vals :
        g0 (semDelta (maxSymbol R) (dBullet (maxSymbol R))) = dDollar (maxSymbol R) ∧
        g0 (semDelta (maxSymbol R) (dZero (maxSymbol R))) = dOne (maxSymbol R) := by
      obtain ⟨h1, h2⟩ := evalGStar_eq_dollar_inv hK1 hg0_eq.symm
      exact ⟨Fin.ext h1, Fin.ext h2⟩
    have hB0 : Denotes (Fin (maxSymbol R + 5)) (semEnvG R (m + 1) 0) (B ^ fvar (varP m)) iota
        (dDollar (maxSymbol R)) := by
      have h1 := denotes_abs_open_fresh hg0_den hfresh
        (semDelta (maxSymbol R) (dBullet (maxSymbol R)))
      rw [semEnvG_update_bullet (Nat.zero_le m), hg0_vals.1] at h1
      exact h1
    have hBlast : Denotes (Fin (maxSymbol R + 5)) (semEnvG R (m + 1) (m + 1 + 1))
        (B ^ fvar (varP m)) iota (dOne (maxSymbol R)) := by
      have h1 := denotes_abs_open_fresh hg0_den hfresh
        (semDelta (maxSymbol R) (dZero (maxSymbol R)))
      rw [semEnvG_update_zero, hg0_vals.2] at h1
      exact h1
    have hBmid : ∀ i : ℕ, 1 ≤ i → i ≤ m + 1 →
        Denotes (Fin (maxSymbol R + 5)) (semEnvG R (m + 1) i) (B ^ fvar (varP m)) iota
          (dZero (maxSymbol R)) := by
      intro i hi1 him1
      by_cases hle : i ≤ m
      · obtain ⟨_, gi, hgi_den, hgi_eq⟩ := hinv i _ (hmid i hi1 hle)
        have hgi_0 : gi (semDelta (maxSymbol R) (dBullet (maxSymbol R))) = dZero (maxSymbol R) :=
          Fin.ext (evalGStar_eq_zero_inv hgi_eq.symm)
        have h1 := denotes_abs_open_fresh hgi_den hfresh
          (semDelta (maxSymbol R) (dBullet (maxSymbol R)))
        rw [semEnvG_update_bullet hle, hgi_0] at h1
        exact h1
      · have him : i = m + 1 := by omega
        subst him
        obtain ⟨_, gl, hgl_den, hgl_eq⟩ := hinv (m + 1) _ hlast
        have hgl_0 : gl (semDelta (maxSymbol R) (dOne (maxSymbol R))) = dZero (maxSymbol R) :=
          Fin.ext (evalGStar_eq_one_inv hK1 hgl_eq.symm)
        have h1 := denotes_abs_open_fresh hgl_den hfresh
          (semDelta (maxSymbol R) (dOne (maxSymbol R)))
        rw [semEnvG_update_one, hgl_0] at h1
        exact h1
    exact ih (Nat.succ_pos m) hB0 hBmid hBlast

/-! ### Completeness of `uniformFiniteFun R` (`SSTS01 R → PartialLambdaDefinable`) -/

private lemma semBuildQ {R : SSTS} {m : ℕ} {w : List ℕ} (hlen : w.length = m + 1)
    (hw : SSTSRewrites R w (List.replicate (m + 1) 1)) :
    ∃ N : LTerm,
      HasType (gammaCtx R.length iota m) N iota ∧
      IsNormal N ∧
      Denotes (Fin (maxSymbol R + 5)) (semEnvH R m) N iota (dOne (maxSymbol R)) ∧
      Denotes (Fin (maxSymbol R + 5)) (semEnvG R m 0) N iota (dOne (maxSymbol R)) ∧
      (∀ i : Fin (m + 1),
        ∃ hw_lt : w[i.1]'(by omega) < maxSymbol R + 5,
          Denotes (Fin (maxSymbol R + 5)) (semEnvG R m (i.1 + 1)) N iota ⟨w[i.1], hw_lt⟩) := by
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  revert hlen
  generalize htarget : List.replicate (m + 1) 1 = target at hw
  induction hw using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hlen; subst htarget
    refine ⟨fvar varZ1,
      Typing.var (gammaCtx_wf R.length iota m) (mem_gammaCtx_z1 R.length m iota),
      isNormal_fvar varZ1,
      Denotes.fvar (by rw [semEnvH_eq, semEnvFromInput_varZ1]; rfl),
      Denotes.fvar (by rw [semEnvG, semEnvFromInput_varZ1]; rfl),
      fun i ↦ ⟨by simp only [List.getElem_replicate]; omega, ?_⟩⟩
    have hrep : (List.replicate (m + 1) 1)[i.1]'(by omega) = 1 := by simp
    refine Denotes.fvar ?_
    rw [semEnvG, semEnvFromInput_varZ1]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [inputG_z1Val, hrep])))
  | @head u v hstep hrest ih =>
    intro hlen
    have huv := sstsStep_iff_index.mp hstep
    obtain ⟨hlen_uv, r, hr_mem, j, hj_lt, huj, huj1, hvj, hvj1, hother⟩ := huv
    have hv_len : v.length = m + 1 := by omega
    obtain ⟨N', hN'_ty, hN'_norm, hN'_H, hN'_G0, hN'_Gi⟩ := ih hv_len
    obtain ⟨k, hk, hr_eq⟩ := List.mem_iff_getElem.mp hr_mem
    have hbd := rule_le_maxSymbol hr_mem
    have hjm : j < m := by omega
    let N : LTerm := .app (.app (fvar (varR k)) (fvar (varP j))) N'
    have hN_ty : HasType (gammaCtx R.length iota m) N iota :=
      Typing.app
        (Typing.app (Typing.var (gammaCtx_wf R.length iota m) (mem_gammaCtx_r hk m iota))
          (Typing.var (gammaCtx_wf R.length iota m) (mem_gammaCtx_p hjm iota)))
        hN'_ty
    have hN_norm : IsNormal N := by
      have h := isNormal_multiApp_fvar (y := varR k) (args := [fvar (varP j), N']) (fun t ht ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact isNormal_fvar _
        · exact hN'_norm)
      simpa [multiApp] using h
    have hN_H : Denotes (Fin (maxSymbol R + 5)) (semEnvH R m) N iota (dOne (maxSymbol R)) := by
      have h1 := Denotes.app
        (Denotes.app (Denotes.fvar (semEnvFromInput_varR hk (inputH R) _))
          (Denotes.fvar (semEnvFromInput_varP hjm (inputH R) _))) hN'_H
      have hval : (inputH R).rVals ⟨k, hk⟩
          (semDelta (maxSymbol R) (dBullet (maxSymbol R))) (dOne (maxSymbol R)) =
          dOne (maxSymbol R) := by
        apply Fin.ext; simp [inputH_rVals, semHR_val]
      rwa [hval] at h1
    have hN_G0 : Denotes (Fin (maxSymbol R + 5)) (semEnvG R m 0) N iota (dOne (maxSymbol R)) := by
      have h1 := Denotes.app
        (Denotes.app (Denotes.fvar (semEnvFromInput_varR hk (inputG R (dBullet (maxSymbol R))) _))
          (Denotes.fvar (semEnvFromInput_varP hjm (inputG R (dBullet (maxSymbol R))) _))) hN'_G0
      have hval : (inputG R (dBullet (maxSymbol R))).rVals ⟨k, hk⟩
          (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) j 0, posSym_lt hK1 j 0⟩)
          (dOne (maxSymbol R)) = dOne (maxSymbol R) := by
        apply Fin.ext; simp [inputG_rVals, semGR_val, posSym_zero, evalGR_bullet]
      rwa [hval] at h1
    refine ⟨N, hN_ty, hN_norm, hN_H, hN_G0, fun i ↦ ?_⟩
    obtain ⟨hvi_lt, hN'i⟩ := hN'_Gi i
    have h1 := Denotes.app
      (Denotes.app (Denotes.fvar (semEnvFromInput_varR hk (inputG R (dBullet (maxSymbol R))) _))
        (Denotes.fvar (semEnvFromInput_varP hjm (inputG R (dBullet (maxSymbol R))) _))) hN'i
    by_cases h1j : i.1 = j
    · have hu := huj; rw [← h1j, List.getElem?_eq_getElem (by omega)] at hu
      have hv' := hvj; rw [← h1j, List.getElem?_eq_getElem (by omega)] at hv'
      simp only [Option.some.injEq] at hu hv'
      have hu_lt : u[i.1]'(by omega) < maxSymbol R + 5 := by omega
      refine ⟨hu_lt, ?_⟩
      have hval : (inputG R (dBullet (maxSymbol R))).rVals ⟨k, hk⟩
          (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) j (i.1 + 1), posSym_lt hK1 j (i.1 + 1)⟩)
          ⟨v[i.1]'(by omega), hvi_lt⟩ = ⟨u[i.1]'(by omega), hu_lt⟩ := by
        apply Fin.ext
        have hpj := posSym_hit_one (K := maxSymbol R) (j := j) (t := i.1 + 1) (by omega)
        simp [inputG_rVals, semGR_val, hpj, evalGR_one, hr_eq, hu, hv']
      rwa [hval] at h1
    · by_cases h2j : i.1 = j + 1
      · have hu := huj1; rw [← h2j, List.getElem?_eq_getElem (by omega)] at hu
        have hv' := hvj1; rw [← h2j, List.getElem?_eq_getElem (by omega)] at hv'
        simp only [Option.some.injEq] at hu hv'
        have hu_lt : u[i.1]'(by omega) < maxSymbol R + 5 := by omega
        refine ⟨hu_lt, ?_⟩
        have hval : (inputG R (dBullet (maxSymbol R))).rVals ⟨k, hk⟩
            (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) j (i.1 + 1), posSym_lt hK1 j (i.1 + 1)⟩)
            ⟨v[i.1]'(by omega), hvi_lt⟩ = ⟨u[i.1]'(by omega), hu_lt⟩ := by
          apply Fin.ext
          have hpj1 := posSym_hit_zero (K := maxSymbol R) (j := j) (t := i.1 + 1) (by omega)
          simp [inputG_rVals, semGR_val, hpj1, evalGR_zero, hr_eq, hu, hv']
        rwa [hval] at h1
      · have ho := hother i.1 h1j h2j
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at ho
        simp only [Option.some.injEq] at ho
        have hu_lt : u[i.1]'(by omega) < maxSymbol R + 5 := by omega
        refine ⟨hu_lt, ?_⟩
        have hval : (inputG R (dBullet (maxSymbol R))).rVals ⟨k, hk⟩
            (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) j (i.1 + 1), posSym_lt hK1 j (i.1 + 1)⟩)
            ⟨v[i.1]'(by omega), hvi_lt⟩ = ⟨u[i.1]'(by omega), hu_lt⟩ := by
          apply Fin.ext
          have hpb := posSym_bullet (K := maxSymbol R) (j := j) (t := i.1 + 1) (by omega) (by omega)
          simp [inputG_rVals, semGR_val, hpb, evalGR_bullet, ho]
        rwa [hval] at h1

private lemma semEnvG_matches_gammaCtx (R : SSTS) (m t : ℕ) :
    EnvMatchesCtx (Fin (maxSymbol R + 5)) (gammaCtx R.length iota m) (semEnvG R m t) := by
  intro p hp
  rcases gammaCtx_mem_cases hp with
      ⟨j, hjm, h1, h2⟩ | ⟨k, hk, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases p with ⟨x, σ⟩; dsimp only at h1 h2; subst h1; subst h2
    exact ⟨_, semEnvFromInput_varP hjm _ _⟩
  · rcases p with ⟨x, σ⟩; dsimp only at h1 h2; subst h1; subst h2
    exact ⟨_, semEnvFromInput_varR hk _ _⟩
  · rcases p with ⟨x, σ⟩; dsimp only at h1 h2; subst h1; subst h2
    exact ⟨_, semEnvFromInput_varZ0 _ _⟩
  · rcases p with ⟨x, σ⟩; dsimp only at h1 h2; subst h1; subst h2
    exact ⟨_, semEnvFromInput_varZ1 _ _⟩
  · rcases p with ⟨x, σ⟩; dsimp only at h1 h2; subst h1; subst h2
    exact ⟨_, semEnvFromInput_varZStar _ _⟩

private lemma semEnvH_matches_gammaCtx (R : SSTS) (m : ℕ) :
    EnvMatchesCtx (Fin (maxSymbol R + 5)) (gammaCtx R.length iota m) (semEnvH R m) := by
  intro p hp
  rcases gammaCtx_mem_cases hp with
      ⟨j, hjm, h1, h2⟩ | ⟨k, hk, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases p with ⟨x, σ⟩; dsimp only at h1 h2; subst h1; subst h2
    exact ⟨_, semEnvFromInput_varP hjm _ _⟩
  · rcases p with ⟨x, σ⟩; dsimp only at h1 h2; subst h1; subst h2
    exact ⟨_, semEnvFromInput_varR hk _ _⟩
  · rcases p with ⟨x, σ⟩; dsimp only at h1 h2; subst h1; subst h2
    exact ⟨_, semEnvFromInput_varZ0 _ _⟩
  · rcases p with ⟨x, σ⟩; dsimp only at h1 h2; subst h1; subst h2
    exact ⟨_, semEnvFromInput_varZ1 _ _⟩
  · rcases p with ⟨x, σ⟩; dsimp only at h1 h2; subst h1; subst h2
    exact ⟨_, semEnvFromInput_varZStar _ _⟩

private lemma semBuildR {R : SSTS} {m : ℕ} (hm : 0 < m) {N : LTerm}
    (hN_ty : HasType (gammaCtx R.length iota m) N iota) (hN_norm : IsNormal N)
    (hN_H : Denotes (Fin (maxSymbol R + 5)) (semEnvH R m) N iota (dOne (maxSymbol R)))
    (hN_G0 : Denotes (Fin (maxSymbol R + 5)) (semEnvG R m 0) N iota (dOne (maxSymbol R)))
    (hN_Gi : ∀ i : Fin (m + 1),
      Denotes (Fin (maxSymbol R + 5)) (semEnvG R m (i.1 + 1)) N iota (dZero (maxSymbol R))) :
    ∀ d < m,
      ∃ M : LTerm,
        HasType (gammaCtx R.length iota (m - d)) M iota ∧
        IsNormal M ∧
        Denotes (Fin (maxSymbol R + 5)) (semEnvH R (m - d)) M iota (dDollar (maxSymbol R)) ∧
        Denotes (Fin (maxSymbol R + 5)) (semEnvG R (m - d) 0) M iota (dDollar (maxSymbol R)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ m - d →
          Denotes (Fin (maxSymbol R + 5)) (semEnvG R (m - d) i) M iota (dZero (maxSymbol R))) ∧
        Denotes (Fin (maxSymbol R + 5)) (semEnvG R (m - d) (m - d + 1)) M iota
          (dOne (maxSymbol R)) := by
  have hK1 : 1 ≤ maxSymbol R := maxSymbol_pos R
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    let M : LTerm := .app (.app (fvar varZ0) (fvar (varP (m - 1)))) N
    have hM_ty : HasType (gammaCtx R.length iota m) M iota :=
      Typing.app
        (Typing.app (Typing.var (gammaCtx_wf R.length iota m) (mem_gammaCtx_z0 R.length m iota))
          (Typing.var (gammaCtx_wf R.length iota m) (mem_gammaCtx_p (by omega) iota)))
        hN_ty
    have hM_norm : IsNormal M := by
      have h := isNormal_multiApp_fvar (y := varZ0) (args := [fvar (varP (m - 1)), N])
        (fun t ht ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact isNormal_fvar _
          · exact hN_norm)
      simpa [multiApp] using h
    refine ⟨M, hM_ty, hM_norm, ?_, ?_, ?_, ?_⟩
    · have h1 := Denotes.app
        (Denotes.app (Denotes.fvar (semEnvFromInput_varZ0 (inputH R) _))
          (Denotes.fvar (semEnvFromInput_varP (show m - 1 < m by omega) (inputH R) _))) hN_H
      have hval : (inputH R).z0Val (semDelta (maxSymbol R) (dBullet (maxSymbol R)))
          (dOne (maxSymbol R)) = dDollar (maxSymbol R) := by
        apply Fin.ext; simp [inputH_z0Val, semH0_val]
      rwa [hval] at h1
    · have h1 := Denotes.app
        (Denotes.app (Denotes.fvar (semEnvFromInput_varZ0 (inputG R (dBullet (maxSymbol R))) _))
          (Denotes.fvar (semEnvFromInput_varP (show m - 1 < m by omega)
            (inputG R (dBullet (maxSymbol R))) _))) hN_G0
      have hval : (inputG R (dBullet (maxSymbol R))).z0Val
          (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) (m - 1) 0, posSym_lt hK1 (m - 1) 0⟩)
          (dOne (maxSymbol R)) = dDollar (maxSymbol R) := by
        apply Fin.ext; simp [inputG_z0Val, semG0_val, posSym_zero, evalG0_bullet_one]
      rwa [hval] at h1
    · intro i hi1 him
      have hNi' : Denotes (Fin (maxSymbol R + 5)) (semEnvG R m i) N iota (dZero (maxSymbol R)) := by
        have h := hN_Gi ⟨i - 1, by omega⟩
        have heq : i - 1 + 1 = i := by omega
        simpa only [heq] using h
      have h1 := Denotes.app
        (Denotes.app (Denotes.fvar (semEnvFromInput_varZ0 (inputG R (dBullet (maxSymbol R))) _))
          (Denotes.fvar (semEnvFromInput_varP (show m - 1 < m by omega)
            (inputG R (dBullet (maxSymbol R))) _))) hNi'
      have hval : (inputG R (dBullet (maxSymbol R))).z0Val
          (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) (m - 1) i, posSym_lt hK1 (m - 1) i⟩)
          (dZero (maxSymbol R)) = dZero (maxSymbol R) := by
        apply Fin.ext
        rw [inputG_z0Val, semG0_val, semDelta_dTop, dZero_val]
        dsimp only
        by_cases hik : i = m
        · rw [posSym_hit_one (by omega), evalG0_one_zero]
        · rw [posSym_bullet (by omega) (by omega), evalG0_bullet_zero]
      rwa [hval] at h1
    · have h1 := Denotes.app
        (Denotes.app (Denotes.fvar (semEnvFromInput_varZ0 (inputG R (dBullet (maxSymbol R))) _))
          (Denotes.fvar (semEnvFromInput_varP (show m - 1 < m by omega)
            (inputG R (dBullet (maxSymbol R))) _))) (hN_Gi ⟨m, by omega⟩)
      have hval : (inputG R (dBullet (maxSymbol R))).z0Val
          (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) (m - 1) (m + 1),
            posSym_lt hK1 (m - 1) (m + 1)⟩)
          (dZero (maxSymbol R)) = dOne (maxSymbol R) := by
        apply Fin.ext
        rw [inputG_z0Val, semG0_val, semDelta_dTop, dZero_val, dOne_val]
        dsimp only
        rw [posSym_hit_zero (by omega), evalG0_zero_zero]
      rwa [hval] at h1
  | succ d ih =>
    intro hdm
    obtain ⟨M', hM'_ty, hM'_norm, hM'_H, hM'_G0, hM'_Gmid, hM'_Glast⟩ := ih (by omega)
    set k := m - (d + 1)
    have hk1 : 1 ≤ k := by omega
    have hsucc : m - d = k + 1 := by omega
    rw [hsucc] at hM'_ty hM'_H hM'_G0 hM'_Gmid hM'_Glast
    let B : LTerm := M' ^* varP k
    have hfresh : varP k ∉ B.fv := by simp [B, close_var_not_fvar]
    have hB_open : B ^ fvar (varP k) = M' := by
      rw [close_open_to_subst _ _ _ hM'_ty.lc (LC.fvar (varP k)), subst_refl]
    have hB_ty : HasType (gammaCtx R.length iota k) B.abs (tyP iota ⤳ iota) :=
      HasType.abs_of_fresh (x := varP k)
        (by
          simp only [Finset.mem_union, not_or]
          exact ⟨varP_not_mem_gammaCtx_dom R.length k iota, hfresh⟩)
        (by rw [hB_open]; exact hM'_ty)
    have hB_norm : IsNormal B.abs := by
      rintro ⟨T, hs⟩
      cases hs with
      | base hb => cases hb
      | abs L hL =>
        obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ B.fv)
        have hstep_x := hL x (fun hc ↦ hx (Finset.mem_union_left _ hc))
        have hsub := FullBeta.redex_subst_cong_lc _ _ (fvar (varP k)) x hstep_x (LC.fvar (varP k))
        rw [← subst_intro x (fvar (varP k)) B (fun hc ↦ hx (Finset.mem_union_right _ hc)),
          hB_open] at hsub
        exact hM'_norm ⟨_, hsub⟩
    let M : LTerm := .app (.app (fvar varZStar) (fvar (varP (k - 1)))) B.abs
    have hM_ty : HasType (gammaCtx R.length iota k) M iota :=
      Typing.app
        (Typing.app (Typing.var (gammaCtx_wf R.length iota k) (mem_gammaCtx_zStar R.length k iota))
          (Typing.var (gammaCtx_wf R.length iota k) (mem_gammaCtx_p (by omega) iota)))
        hB_ty
    have hM_norm : IsNormal M := by
      have h := isNormal_multiApp_fvar (y := varZStar) (args := [fvar (varP (k - 1)), B.abs])
        (fun t ht ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact isNormal_fvar _
          · exact hB_norm)
      simpa [multiApp] using h
    refine ⟨M, hM_ty, hM_norm, ?_, ?_, ?_, ?_⟩
    · obtain ⟨g, hg_den⟩ := hasType_exists_denotes hB_ty (semEnvH_matches_gammaCtx R k)
      have hgb_den := denotes_abs_open_fresh hg_den hfresh
        (semDelta (maxSymbol R) (dBullet (maxSymbol R)))
      rw [hB_open, semEnvFromInput_update_varP] at hgb_den
      have hupd : Function.update (fun _ : ℕ ↦ semDelta (maxSymbol R) (dBullet (maxSymbol R))) k
          (semDelta (maxSymbol R) (dBullet (maxSymbol R))) =
          fun _ ↦ semDelta (maxSymbol R) (dBullet (maxSymbol R)) := by
        funext j; by_cases hj : j = k <;> simp [hj]
      rw [hupd] at hgb_den
      have hgb_eq : g (semDelta (maxSymbol R) (dBullet (maxSymbol R))) = dDollar (maxSymbol R) :=
        denotes_unique_of_normal hM'_ty.lc hM'_norm hgb_den hM'_H
      have h1 := Denotes.app
        (Denotes.app (Denotes.fvar (semEnvFromInput_varZStar (inputH R) _))
          (Denotes.fvar (semEnvFromInput_varP (show k - 1 < k by omega) (inputH R) _))) hg_den
      have hval : (inputH R).zStarVal (semDelta (maxSymbol R) (dBullet (maxSymbol R))) g =
          dDollar (maxSymbol R) := by
        apply Fin.ext
        rw [inputH_zStarVal]
        simpa [hgb_eq] using semHStar_val (maxSymbol R)
          (semDelta (maxSymbol R) (dBullet (maxSymbol R))) g
      rwa [hval] at h1
    · obtain ⟨g, hg_den⟩ := hasType_exists_denotes hB_ty (semEnvG_matches_gammaCtx R k 0)
      have hgb_den := denotes_abs_open_fresh hg_den hfresh
        (semDelta (maxSymbol R) (dBullet (maxSymbol R)))
      rw [hB_open, semEnvG_update_bullet (Nat.zero_le k)] at hgb_den
      have hgb_eq : g (semDelta (maxSymbol R) (dBullet (maxSymbol R))) = dDollar (maxSymbol R) :=
        denotes_unique_of_normal hM'_ty.lc hM'_norm hgb_den hM'_G0
      have hg0_den := denotes_abs_open_fresh hg_den hfresh
        (semDelta (maxSymbol R) (dZero (maxSymbol R)))
      rw [hB_open, semEnvG_update_zero] at hg0_den
      have hg0_eq : g (semDelta (maxSymbol R) (dZero (maxSymbol R))) = dOne (maxSymbol R) :=
        denotes_unique_of_normal hM'_ty.lc hM'_norm hg0_den hM'_Glast
      have h1 := Denotes.app
        (Denotes.app (Denotes.fvar (semEnvFromInput_varZStar (inputG R (dBullet (maxSymbol R))) _))
          (Denotes.fvar (semEnvFromInput_varP (show k - 1 < k by omega)
            (inputG R (dBullet (maxSymbol R))) _))) hg_den
      have hval : (inputG R (dBullet (maxSymbol R))).zStarVal
          (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) (k - 1) 0, posSym_lt hK1 (k - 1) 0⟩) g =
          dDollar (maxSymbol R) := by
        apply Fin.ext
        rw [inputG_zStarVal]
        have h := semGStar_val hK1
          (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) (k - 1) 0, posSym_lt hK1 (k - 1) 0⟩) g
        simpa [hgb_eq, hg0_eq, posSym_zero, evalGStar_bullet_dollar_one] using h
      rwa [hval] at h1
    · intro i hi1 hik
      obtain ⟨g, hg_den⟩ := hasType_exists_denotes hB_ty (semEnvG_matches_gammaCtx R k i)
      have hgb_den := denotes_abs_open_fresh hg_den hfresh
        (semDelta (maxSymbol R) (dBullet (maxSymbol R)))
      rw [hB_open, semEnvG_update_bullet hik] at hgb_den
      have hgb_eq : g (semDelta (maxSymbol R) (dBullet (maxSymbol R))) = dZero (maxSymbol R) :=
        denotes_unique_of_normal hM'_ty.lc hM'_norm hgb_den (hM'_Gmid i hi1 (by omega))
      have h1 := Denotes.app
        (Denotes.app (Denotes.fvar (semEnvFromInput_varZStar (inputG R (dBullet (maxSymbol R))) _))
          (Denotes.fvar (semEnvFromInput_varP (show k - 1 < k by omega)
            (inputG R (dBullet (maxSymbol R))) _))) hg_den
      have hval : (inputG R (dBullet (maxSymbol R))).zStarVal
          (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) (k - 1) i, posSym_lt hK1 (k - 1) i⟩) g =
          dZero (maxSymbol R) := by
        apply Fin.ext
        rw [inputG_zStarVal]
        have h := semGStar_val hK1
          (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) (k - 1) i, posSym_lt hK1 (k - 1) i⟩) g
        rw [h, semDelta_dTop, hgb_eq, dZero_val]
        dsimp only
        by_cases hik' : i = k
        · rw [posSym_hit_one (by omega), evalGStar_one_zero]
        · rw [posSym_bullet (by omega) (by omega), evalGStar_bullet_zero]
      rwa [hval] at h1
    · obtain ⟨g, hg_den⟩ := hasType_exists_denotes hB_ty (semEnvG_matches_gammaCtx R k (k + 1))
      have hg1_den := denotes_abs_open_fresh hg_den hfresh
        (semDelta (maxSymbol R) (dOne (maxSymbol R)))
      rw [hB_open, semEnvG_update_one] at hg1_den
      have hg1_eq : g (semDelta (maxSymbol R) (dOne (maxSymbol R))) = dZero (maxSymbol R) :=
        denotes_unique_of_normal hM'_ty.lc hM'_norm hg1_den (hM'_Gmid (k + 1) (by omega) le_rfl)
      have h1 := Denotes.app
        (Denotes.app (Denotes.fvar (semEnvFromInput_varZStar (inputG R (dBullet (maxSymbol R))) _))
          (Denotes.fvar (semEnvFromInput_varP (show k - 1 < k by omega)
            (inputG R (dBullet (maxSymbol R))) _))) hg_den
      have hval : (inputG R (dBullet (maxSymbol R))).zStarVal
          (semDelta (maxSymbol R) ⟨posSym (maxSymbol R) (k - 1) (k + 1),
            posSym_lt hK1 (k - 1) (k + 1)⟩) g = dOne (maxSymbol R) := by
        apply Fin.ext
        rw [inputG_zStarVal]
        have h := semGStar_val hK1 (semDelta (maxSymbol R)
          ⟨posSym (maxSymbol R) (k - 1) (k + 1), posSym_lt hK1 (k - 1) (k + 1)⟩) g
        rw [h, semDelta_dTop, hg1_eq, dZero_val, dOne_val]
        dsimp only
        rw [posSym_hit_zero (by omega), evalGStar_zero_zero]
      rwa [hval] at h1

/-! ### Equivalence `(1) ↔ (4)` and Proposition `prop:uniform` (`main.tex` L968–976) -/

/-- Equivalence `(1) ↔ (4)` of Proposition `prop:uniform` (`main.tex` L968–984):
Problem `0^+ ⇒^* 1^+` holds iff the 4-entry finite function `uniformFiniteFun R` is
$\lambda$-definable over `Fin (maxSymbol R + 5)`. -/
theorem ssts01_iff_lambdaDefinable (R : SSTS) :
    SSTS01 R ↔ PartialLambdaDefinable (uniformFiniteFun R) := by
  constructor
  · intro h
    obtain ⟨m, hm, hrew⟩ := (ssts01_iff_exists_pos_succ R).mp h
    obtain ⟨N, hN_ty, hN_norm, hN_H, hN_G0, hN_Gi⟩ := semBuildQ (by simp) hrew
    have hN_Gi0 : ∀ i : Fin (m + 1),
        Denotes (Fin (maxSymbol R + 5)) (semEnvG R m (i.1 + 1)) N iota (dZero (maxSymbol R)) := by
      intro i
      obtain ⟨hlt, hd⟩ := hN_Gi i
      have heq : (⟨(List.replicate (m + 1) 0)[i.1]'(by simp; omega), hlt⟩ :
          Fin (maxSymbol R + 5)) = dZero (maxSymbol R) := by apply Fin.ext; simp
      rwa [heq] at hd
    obtain ⟨M1, hM1_ty, hM1_norm, hM1_H, hM1_G0, hM1_Gmid, hM1_Glast⟩ :=
      semBuildR hm hN_ty hN_norm hN_H hN_G0 hN_Gi0 (m - 1) (by omega)
    have hsub : m - (m - 1) = 1 := by omega
    rw [hsub] at hM1_ty hM1_H hM1_G0 hM1_Gmid hM1_Glast
    let M : LTerm := closeList (shapeVars R.length) M1
    have hM_ty : HasType [] M (sigmaType R.length iota) := by
      have hlen : (shapeVars R.length).length = (shapeTypes R.length iota).length := by simp
      have hperm := shapeVars_zip_shapeTypes_perm R.length iota
      have hcl := HasType.closeList_typing (Γ := []) hlen (shapeVars_nodup R.length)
        (fun _ _ hc ↦ by simp [Context.dom] at hc)
        (hM1_ty.perm (by simpa using hperm.symm))
      simpa only [arrList_shapeTypes] using hcl
    obtain ⟨f, hf_den⟩ := hasType_exists_denotes hM_ty (fun _ h ↦ nomatch h)
    refine ⟨M, hM_ty, f, hf_den, fun entry hentry ↦ ?_⟩
    simp only [uniformFiniteFun_table, List.mem_cons, List.not_mem_nil, or_false] at hentry
    rcases hentry with rfl | rfl | rfl | rfl
    · have h1 := denotes_closeList_shapeVars hM1_ty.lc hf_den (inputH R)
      exact denotes_unique_of_normal hM1_ty.lc hM1_norm h1 hM1_H
    · have h1 := denotes_closeList_shapeVars hM1_ty.lc hf_den (inputG R (dBullet (maxSymbol R)))
      rw [← semEnvG_one_0] at h1
      exact denotes_unique_of_normal hM1_ty.lc hM1_norm h1 hM1_G0
    · have h1 := denotes_closeList_shapeVars hM1_ty.lc hf_den (inputG R (dOne (maxSymbol R)))
      rw [← semEnvG_one_1] at h1
      exact denotes_unique_of_normal hM1_ty.lc hM1_norm h1 (hM1_Gmid 1 le_rfl le_rfl)
    · have h1 := denotes_closeList_shapeVars hM1_ty.lc hf_den (inputG R (dZero (maxSymbol R)))
      rw [← semEnvG_one_2] at h1
      exact denotes_unique_of_normal hM1_ty.lc hM1_norm h1 hM1_Glast
  · rintro ⟨M, hM_ty, f, hf_den, htable⟩
    obtain ⟨M', hsteps, hM'_norm, hM'_ty⟩ := hM_ty.exists_normal
    have hf'_den : Denotes (Fin (maxSymbol R + 5)) (fun _ ↦ none) M' (sigmaType R.length iota) f :=
      denotes_betaSteps hsteps hf_den
    obtain ⟨M1, hM'_eq, hM1_norm, hM1_ty⟩ := peel_sigmaType_normal hM'_ty hM'_norm
    rw [hM'_eq] at hf'_den
    have hH_val : applySigmaModel f (inputH R).rVals (inputH R).z0Val (inputH R).z1Val
        (inputH R).zStarVal (inputH R).p0Val = dDollar (maxSymbol R) :=
      htable _ List.mem_cons_self
    have hGb_val : applySigmaModel f (inputG R (dBullet (maxSymbol R))).rVals
        (inputG R (dBullet (maxSymbol R))).z0Val (inputG R (dBullet (maxSymbol R))).z1Val
        (inputG R (dBullet (maxSymbol R))).zStarVal (inputG R (dBullet (maxSymbol R))).p0Val =
        dDollar (maxSymbol R) :=
      htable _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hG1_val : applySigmaModel f (inputG R (dOne (maxSymbol R))).rVals
        (inputG R (dOne (maxSymbol R))).z0Val (inputG R (dOne (maxSymbol R))).z1Val
        (inputG R (dOne (maxSymbol R))).zStarVal (inputG R (dOne (maxSymbol R))).p0Val =
        dZero (maxSymbol R) :=
      htable _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hG0_val : applySigmaModel f (inputG R (dZero (maxSymbol R))).rVals
        (inputG R (dZero (maxSymbol R))).z0Val (inputG R (dZero (maxSymbol R))).z1Val
        (inputG R (dZero (maxSymbol R))).zStarVal (inputG R (dZero (maxSymbol R))).p0Val =
        dOne (maxSymbol R) :=
      htable _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hM1_H : Denotes (Fin (maxSymbol R + 5)) (semEnvH R 1) M1 iota (dDollar (maxSymbol R)) :=
      hH_val ▸ denotes_closeList_shapeVars hM1_ty.lc hf'_den (inputH R)
    have hM1_R : InR R.length 1 M1 :=
      semH_inR (termSize M1) 1 M1 le_rfl hM1_ty hM1_norm (dDollar (maxSymbol R)) hM1_H rfl
    have hM1_Gb : Denotes (Fin (maxSymbol R + 5)) (semEnvG R 1 0) M1 iota
        (dDollar (maxSymbol R)) := by
      have h1 := denotes_closeList_shapeVars hM1_ty.lc hf'_den (inputG R (dBullet (maxSymbol R)))
      rw [← semEnvG_one_0] at h1; exact hGb_val ▸ h1
    have hM1_G1 : Denotes (Fin (maxSymbol R + 5)) (semEnvG R 1 1) M1 iota
        (dZero (maxSymbol R)) := by
      have h1 := denotes_closeList_shapeVars hM1_ty.lc hf'_den (inputG R (dOne (maxSymbol R)))
      rw [← semEnvG_one_1] at h1; exact hG1_val ▸ h1
    have hM1_G0 : Denotes (Fin (maxSymbol R + 5)) (semEnvG R 1 2) M1 iota
        (dOne (maxSymbol R)) := by
      have h1 := denotes_closeList_shapeVars hM1_ty.lc hf'_den (inputG R (dZero (maxSymbol R)))
      rw [← semEnvG_one_2] at h1; exact hG0_val ▸ h1
    exact semG_inR_sound hM1_R Nat.one_pos hM1_Gb
      (fun i hi1 hi2 ↦ by
        have hi : i = 1 := by omega
        rw [hi]; exact hM1_G1) hM1_G0

/-- Proposition `prop:uniform` (`main.tex` L968–976): for any simple semi-Thue system `R`, the four
statements (1) `SSTS01 R`, (2) `HOMbeta (homInstance R)`, (3) `ITyInhabited (uniformITy R)`, and
(4) `PartialLambdaDefinable (uniformFiniteFun R)` are mutually equivalent. -/
theorem uniform_tfae (R : SSTS) :
    List.TFAE
      [SSTS01 R,
       HOMbeta (homInstance R),
       ITyInhabited (uniformITy R),
       PartialLambdaDefinable (uniformFiniteFun R)] := by
  refine List.tfae_of_forall (b := SSTS01 R) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (ssts01_iff_hombeta R).symm
  · exact (ssts01_iff_ityInhabited R).symm
  · exact (ssts01_iff_lambdaDefinable R).symm

/-! ### Joint Non-Vacuity Witnesses Across All Four Characterizations -/

/-- Positive non-vacuity witness: on `exampleSSTS`, all four statements in Proposition
`prop:uniform` hold simultaneously. -/
theorem uniform_exampleSSTS :
    SSTS01 exampleSSTS ∧
    HOMbeta (homInstance exampleSSTS) ∧
    ITyInhabited (uniformITy exampleSSTS) ∧
    PartialLambdaDefinable (uniformFiniteFun exampleSSTS) :=
  ⟨ssts01_exampleSSTS,
   (ssts01_iff_hombeta exampleSSTS).mp ssts01_exampleSSTS,
   (ssts01_iff_ityInhabited exampleSSTS).mp ssts01_exampleSSTS,
   (ssts01_iff_lambdaDefinable exampleSSTS).mp ssts01_exampleSSTS⟩

/-- Negative non-vacuity witness: on `exampleNegSSTS`, all four statements in Proposition
`prop:uniform` fail simultaneously. -/
theorem uniform_exampleNegSSTS :
    ¬ SSTS01 exampleNegSSTS ∧
    ¬ HOMbeta (homInstance exampleNegSSTS) ∧
    ¬ ITyInhabited (uniformITy exampleNegSSTS) ∧
    ¬ PartialLambdaDefinable (uniformFiniteFun exampleNegSSTS) :=
  ⟨not_ssts01_exampleNegSSTS,
   fun h ↦ not_ssts01_exampleNegSSTS ((ssts01_iff_hombeta exampleNegSSTS).mpr h),
   fun h ↦ not_ssts01_exampleNegSSTS ((ssts01_iff_ityInhabited exampleNegSSTS).mpr h),
   fun h ↦ not_ssts01_exampleNegSSTS ((ssts01_iff_lambdaDefinable exampleNegSSTS).mpr h)⟩

end Papers.arxiv_2602_02091
