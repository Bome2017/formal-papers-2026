module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallika Roy, "Endo-Twisted Conjugacy and
   Outer Fixed Points in Solvable Baumslag--Solitar Groups", arXiv:2602.11031,
   https://arxiv.org/abs/2602.11031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11031.EndoTwistedConjReduction
public import Papers.arxiv_2602_11031.ExpLinearDiophantine

/-!
# Endo-Twisted Conjugacy Decision Algorithm for $\mathrm{BS}(1, n)$

This module formalizes the main endo-twisted conjugacy decision algorithm and computability
theorems from Section 3 and Theorem 3.2 of
Mallika Roy, *"Endo-Twisted Conjugacy and Outer Fixed Points in Solvable Baumslag--Solitar
Groups"* (`arXiv:2602.11031`, `main.tex`), combining the case-by-case
reductions in `Papers.arxiv_2602_11031.EndoTwistedConjReduction` with the constructive
exponential linear Diophantine solver in `Papers.arxiv_2602_11031.ExpLinearDiophantine` to
establish decidability and primitive-recursive decision algorithms for `BaumslagSolitar 1 n` for
all $n \neq \pm 1$:

- **Decision procedure & primitive recursiveness**: `decideBSEndoTwistedConj` combines the
  $n = 0$ and Type-II divisibility tests (`rightTwistedConj_zero_iff`,
  `rightTwistedConj_typeIIEnd_iff`) with the Type-I exponential Diophantine reduction
  (`rightTwistedConj_typeIEnd_iff_diophantine`) and bounded modular solver (`decideExpLinearEq`),
  and `primrec_decideBSEndoTwistedConj` proves primitive recursiveness for every fixed
  $n \in \mathbb{Z}$.
- **Soundness, completeness, and computability**: `decideBSEndoTwistedConj_eq_true_iff` proves
  exact correctness for all $n \neq \pm 1$; `instDecidableIsBSEndoPair`,
  `primrecPred_isBSEndoPair`, and `instPrimcodableBSEndoPair` provide constructive decidability and
  `Primcodable` encodings on valid endomorphism word pairs; and `computablePred_endoTwistedConj_bs`,
  `computablePred_endoTwistedConj_tuple`, and `computablePred_rightTwistedConj_of_end` establish
  computability of $\mathrm{E\text{-}TCP}(\mathrm{BS}(1, n))$ in all three formulations.

## Main declarations

- `Papers.arxiv_2602_11031.decideBSEndoTwistedConj`,
  `Papers.arxiv_2602_11031.decideBSEndoTwistedConj_def`,
  `Papers.arxiv_2602_11031.primrec_decideBSEndoTwistedConj`,
  `Papers.arxiv_2602_11031.decideBSEndoTwistedConj_eq_true_iff`,
  `Papers.arxiv_2602_11031.instDecidableIsBSEndoPair`,
  `Papers.arxiv_2602_11031.primrecPred_isBSEndoPair`,
  `Papers.arxiv_2602_11031.instPrimcodableBSEndoPair`,
  `Papers.arxiv_2602_11031.computablePred_endoTwistedConj_bs`,
  `Papers.arxiv_2602_11031.computablePred_endoTwistedConj_tuple`,
  `Papers.arxiv_2602_11031.computablePred_rightTwistedConj_of_end`,
  `Papers.arxiv_2602_11031.endoTwistedConj_bs_two_witness`.

## Source correspondence

All labels below refer to `main.tex`:
- Theorem 3.2, overall solvability of
  $\mathrm{E\text{-}TCP}(\mathrm{BS}(1, n))$:
  `Papers.arxiv_2602_11031.decideBSEndoTwistedConj`,
  `Papers.arxiv_2602_11031.primrec_decideBSEndoTwistedConj`,
  `Papers.arxiv_2602_11031.decideBSEndoTwistedConj_eq_true_iff`,
  `Papers.arxiv_2602_11031.computablePred_endoTwistedConj_bs`,
  `Papers.arxiv_2602_11031.computablePred_endoTwistedConj_tuple`,
  `Papers.arxiv_2602_11031.computablePred_rightTwistedConj_of_end`.
-/

@[expose] public section

namespace Papers.arxiv_2602_11031

open BaumslagSolitar

/-! ### Main Endo-Twisted Conjugacy Decision Algorithm and Computability Theorems -/

section MainTheorem

/-- Constructive Boolean decision procedure for the endo-twisted conjugacy problem in
`BaumslagSolitar 1 n`: given generator-image words `(wa, wt)` and element words `(u, v)` in
`FreeGroup (Fin 2)`, decides whether `mk u` and `mk v` are right-twisted conjugate under
`bsEndoOfWords n wa wt h` (for `n ≠ ±1`). -/
def decideBSEndoTwistedConj (n : ℤ) (wa wt u v : FreeGroup (Fin 2)) : Bool :=
  let (ka, pa, _) := evalBS1Word n wa
  let (kt, pt, ct) := evalBS1Word n wt
  let (ku, pu, cu) := evalBS1Word n u
  let (kv, pv, cv) := evalBS1Word n v
  if n = 0 then decide ((1 - ct) ∣ (cv - cu))
  else if ka = 0 then decide ((1 - ct) ∣ (cv - cu))
  else if cu ≠ cv then false
  else decideExpLinearEq n
    (typeICoeffA n kt ku pa pt pu pv cu)
    (typeICoeffB n ka pa pt pu pv cu)
    (typeICoeffC n kt kv pa pt pu pv cu)

/-- Unfolding equation for `Papers.arxiv_2602_11031.decideBSEndoTwistedConj`. -/
theorem decideBSEndoTwistedConj_def (n : ℤ) (wa wt u v : FreeGroup (Fin 2)) :
    decideBSEndoTwistedConj n wa wt u v =
      let (ka, pa, _) := evalBS1Word n wa
      let (kt, pt, ct) := evalBS1Word n wt
      let (ku, pu, cu) := evalBS1Word n u
      let (kv, pv, cv) := evalBS1Word n v
      if n = 0 then decide ((1 - ct) ∣ (cv - cu))
      else if ka = 0 then decide ((1 - ct) ∣ (cv - cu))
      else if cu ≠ cv then false
      else decideExpLinearEq n
        (typeICoeffA n kt ku pa pt pu pv cu)
        (typeICoeffB n ka pa pt pu pv cu)
        (typeICoeffC n kt kv pa pt pu pv cu) := rfl

private lemma primrec_int_toNat : Primrec Int.toNat :=
  (Primrec.sumCasesOn Computability.primrec_intEquivNatSumNat Primrec.snd.to₂
    (Primrec.const 0).to₂).of_eq fun z ↦ by cases z <;> rfl

private lemma primrec₂_int_npow : Primrec₂ ((· ^ ·) : ℤ → ℕ → ℤ) :=
  Primrec₂.of_eq
    (Primrec.nat_rec (Primrec.const (1 : ℤ))
      (Computability.primrec_int_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂)
    fun z m ↦ by
      dsimp only
      induction m with
      | zero => simp
      | succ k ih => rw [pow_succ, ← ih]

private def intEdivCases : ℤ → ℤ → ℤ
  | Int.ofNat m, Int.ofNat n => Int.ofNat (m / n)
  | Int.ofNat m, Int.negSucc n => -Int.ofNat (m / (n + 1))
  | Int.negSucc _, Int.ofNat 0 => 0
  | Int.negSucc m, Int.ofNat (n + 1) => Int.negSucc (m / (n + 1))
  | Int.negSucc m, Int.negSucc n => Int.ofNat (m / (n + 1) + 1)

private lemma intEdivCases_eq (a b : ℤ) : intEdivCases a b = a / b := by
  rcases a with m | m <;> rcases b with (_ | n) | n <;> rfl

private lemma primrec₂_int_ediv : Primrec₂ ((· / ·) : ℤ → ℤ → ℤ) := by
  have hpp : Primrec fun p : ((ℤ × ℤ) × ℕ) × ℕ ↦ Int.ofNat (p.1.2 / p.2) :=
    Computability.primrec_int_ofNat.comp
      (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hpn : Primrec fun p : ((ℤ × ℤ) × ℕ) × ℕ ↦ -Int.ofNat (p.1.2 / (p.2 + 1)) :=
    Computability.primrec_int_neg.comp
      (Computability.primrec_int_ofNat.comp
        (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
  have hnp : Primrec fun p : ((ℤ × ℤ) × ℕ) × ℕ ↦
      (Nat.casesOn p.2 (0 : ℤ) fun n ↦ Int.negSucc (p.1.2 / (n + 1)) : ℤ) :=
    Primrec.nat_casesOn Primrec.snd (Primrec.const (0 : ℤ))
      (Computability.primrec_int_negSucc.comp
        (Primrec.nat_div.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.succ.comp Primrec.snd))).to₂
  have hnn : Primrec fun p : ((ℤ × ℤ) × ℕ) × ℕ ↦ Int.ofNat (p.1.2 / (p.2 + 1) + 1) :=
    Computability.primrec_int_ofNat.comp
      (Primrec.succ.comp
        (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
  have hpos := Primrec.sumCasesOn (α := (ℤ × ℤ) × ℕ)
    (Computability.primrec_intEquivNatSumNat.comp (Primrec.snd.comp Primrec.fst)) hpp.to₂ hpn.to₂
  have hneg := Primrec.sumCasesOn (α := (ℤ × ℤ) × ℕ)
    (Computability.primrec_intEquivNatSumNat.comp (Primrec.snd.comp Primrec.fst)) hnp.to₂ hnn.to₂
  refine Primrec₂.mk <|
    (Primrec.sumCasesOn (Computability.primrec_intEquivNatSumNat.comp Primrec.fst)
      hpos.to₂ hneg.to₂).of_eq fun ⟨a, b⟩ ↦ ?_
  rw [← intEdivCases_eq]
  rcases a with m | m <;> rcases b with (_ | n) | n <;> rfl

private lemma primrec₂_int_emod : Primrec₂ ((· % ·) : ℤ → ℤ → ℤ) :=
  Primrec₂.mk <|
    (Computability.primrec_int_sub.comp Primrec.fst
      (Computability.primrec_int_mul.comp Primrec.snd primrec₂_int_ediv)).of_eq fun ⟨a, b⟩ ↦ by
      have h := Int.mul_ediv_add_emod a b
      exact (eq_sub_of_add_eq' h).symm

private lemma primrecRel_int_dvd : PrimrecRel ((· ∣ ·) : ℤ → ℤ → Prop) :=
  (Primrec.eq.comp (primrec₂_int_emod.comp Primrec.snd Primrec.fst)
    (Primrec.const (0 : ℤ))).of_eq fun _ ↦ Int.dvd_iff_emod_eq_zero.symm

private abbrev WordQuad :=
  (FreeGroup (Fin 2) × FreeGroup (Fin 2)) × (FreeGroup (Fin 2) × FreeGroup (Fin 2))

/-- For every `n : ℤ`, `(wa, wt, u, v) ↦ decideBSEndoTwistedConj n wa wt u v` is primitive
recursive. -/
theorem primrec_decideBSEndoTwistedConj (n : ℤ) :
    Primrec fun q : (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ×
        (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ↦
      decideBSEndoTwistedConj n q.1.1 q.1.2 q.2.1 q.2.2 := by
  let hwa : Primrec fun q : WordQuad ↦ evalBS1Word n q.1.1 :=
    (primrec_evalBS1Word n).comp (Primrec.fst.comp Primrec.fst)
  let hwt : Primrec fun q : WordQuad ↦ evalBS1Word n q.1.2 :=
    (primrec_evalBS1Word n).comp (Primrec.snd.comp Primrec.fst)
  let hu : Primrec fun q : WordQuad ↦ evalBS1Word n q.2.1 :=
    (primrec_evalBS1Word n).comp (Primrec.fst.comp Primrec.snd)
  let hv : Primrec fun q : WordQuad ↦ evalBS1Word n q.2.2 :=
    (primrec_evalBS1Word n).comp (Primrec.snd.comp Primrec.snd)
  let hka := Primrec.fst.comp hwa
  let hpa := Primrec.fst.comp (Primrec.snd.comp hwa)
  let hkt := Primrec.fst.comp hwt
  let hpt := Primrec.fst.comp (Primrec.snd.comp hwt)
  let hct := Primrec.snd.comp (Primrec.snd.comp hwt)
  let hku := Primrec.fst.comp hu
  let hpu := Primrec.fst.comp (Primrec.snd.comp hu)
  let hcu := Primrec.snd.comp (Primrec.snd.comp hu)
  let hkv := Primrec.fst.comp hv
  let hpv := Primrec.fst.comp (Primrec.snd.comp hv)
  let hcv := Primrec.snd.comp (Primrec.snd.comp hv)
  let hdvd : Primrec fun q : WordQuad ↦
      decide ((1 - (evalBS1Word n q.1.2).2.2) ∣
        ((evalBS1Word n q.2.2).2.2 - (evalBS1Word n q.2.1).2.2)) :=
    (primrecRel_int_dvd.comp
      (Computability.primrec_int_sub.comp (Primrec.const (1 : ℤ)) hct)
      (Computability.primrec_int_sub.comp hcv hcu)).decide
  let hdp := primrec_int_toNat.comp hcu
  let hdn := primrec_int_toNat.comp (Computability.primrec_int_neg.comp hcu)
  let hnpow : ∀ {e : WordQuad → ℕ}, Primrec e → Primrec fun q : WordQuad ↦ n ^ e q :=
    fun he ↦ primrec₂_int_npow.comp (Primrec.const n) he
  let hadd2 {a b : WordQuad → ℕ} (ha : Primrec a) (hb : Primrec b) :
      Primrec fun q ↦ a q + b q := Primrec.nat_add.comp ha hb
  let hadd3 {a b c : WordQuad → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
      Primrec fun q ↦ a q + b q + c q := hadd2 (hadd2 ha hb) hc
  let hadd4 {a b c d : WordQuad → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c)
      (hd : Primrec d) : Primrec fun q ↦ a q + b q + c q + d q := hadd2 (hadd3 ha hb hc) hd
  have hA : Primrec fun q : WordQuad ↦
      typeICoeffA n (evalBS1Word n q.1.2).1 (evalBS1Word n q.2.1).1
        (evalBS1Word n q.1.1).2.1 (evalBS1Word n q.1.2).2.1
        (evalBS1Word n q.2.1).2.1 (evalBS1Word n q.2.2).2.1 (evalBS1Word n q.2.1).2.2 :=
    (Computability.primrec_int_add.comp
      (Computability.primrec_int_mul.comp hkt (hnpow (hadd4 hpu hpv hpa hdn)))
      (Computability.primrec_int_mul.comp
        (Computability.primrec_int_mul.comp (Primrec.const (n - 1)) hku)
        (hnpow (hadd4 hpv hpa hpt hdn)))).of_eq fun _ ↦ rfl
  have hB : Primrec fun q : WordQuad ↦
      typeICoeffB n (evalBS1Word n q.1.1).1 (evalBS1Word n q.1.1).2.1
        (evalBS1Word n q.1.2).2.1 (evalBS1Word n q.2.1).2.1
        (evalBS1Word n q.2.2).2.1 (evalBS1Word n q.2.1).2.2 :=
    (Computability.primrec_int_mul.comp
      (Computability.primrec_int_mul.comp (Primrec.const (n - 1))
        (Computability.primrec_int_sub.comp (hnpow (hadd2 hdp hpa))
          (Computability.primrec_int_mul.comp hka (hnpow hdn))))
      (hnpow (hadd3 hpu hpv hpt))).of_eq fun _ ↦ rfl
  have hC : Primrec fun q : WordQuad ↦
      typeICoeffC n (evalBS1Word n q.1.2).1 (evalBS1Word n q.2.2).1
        (evalBS1Word n q.1.1).2.1 (evalBS1Word n q.1.2).2.1
        (evalBS1Word n q.2.1).2.1 (evalBS1Word n q.2.2).2.1 (evalBS1Word n q.2.1).2.2 :=
    (Computability.primrec_int_add.comp
      (Computability.primrec_int_mul.comp
        (Computability.primrec_int_mul.comp (Primrec.const (n - 1)) hkv)
        (hnpow (hadd4 hpu hpa hpt hdn)))
      (Computability.primrec_int_mul.comp hkt (hnpow (hadd4 hpu hpv hpa hdn)))).of_eq
      fun _ ↦ rfl
  have hdioph := (primrec_decideExpLinearEq n).comp (hA.pair (hB.pair hC))
  have hcune : PrimrecPred fun q : WordQuad ↦
      (evalBS1Word n q.2.1).2.2 ≠ (evalBS1Word n q.2.2).2.2 := (Primrec.eq.comp hcu hcv).not
  have hka0 : PrimrecPred fun q : WordQuad ↦ (evalBS1Word n q.1.1).1 = 0 :=
    Primrec.eq.comp hka (Primrec.const (0 : ℤ))
  have hn0 : PrimrecPred fun _ : WordQuad ↦ n = 0 :=
    Primrec.eq.comp (Primrec.const n) (Primrec.const (0 : ℤ))
  refine (Primrec.ite hn0 hdvd
    (Primrec.ite hka0 hdvd (Primrec.ite hcune (Primrec.const false) hdioph))).of_eq fun q ↦ ?_
  rcases q with ⟨⟨wa, wt⟩, ⟨u, v⟩⟩
  rw [decideBSEndoTwistedConj_def]

/-- Correctness of `Papers.arxiv_2602_11031.decideBSEndoTwistedConj`: for `n ≠ ±1` and any
valid endomorphism word pair `h : IsBSEndoPair n wa wt`,
`decideBSEndoTwistedConj n wa wt u v = true` iff `mk u` and `mk v` are right-twisted conjugate
under `bsEndoOfWords n wa wt h`. -/
theorem decideBSEndoTwistedConj_eq_true_iff {n : ℤ} (hn1 : n ≠ 1) (hnm1 : n ≠ -1)
    (wa wt u v : FreeGroup (Fin 2)) (h : IsBSEndoPair n wa wt) :
    decideBSEndoTwistedConj n wa wt u v = true ↔
      RightTwistedConj (bsEndoOfWords n wa wt h)
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} u)
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} v) := by
  rw [decideBSEndoTwistedConj_def]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte, decide_eq_true_eq]
    exact (rightTwistedConj_zero_iff wa wt u v h).symm
  · dsimp only
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn0]
    let ψ := bsEndoOfWords n wa wt h
    let ka := (evalBS1Word n wa).1
    let pa := (evalBS1Word n wa).2.1
    let ca := (evalBS1Word n wa).2.2
    let kt := (evalBS1Word n wt).1
    let pt := (evalBS1Word n wt).2.1
    let ct := (evalBS1Word n wt).2.2
    let ku := (evalBS1Word n u).1
    let pu := (evalBS1Word n u).2.1
    let cu := (evalBS1Word n u).2.2
    let kv := (evalBS1Word n v).1
    let pv := (evalBS1Word n v).2.1
    let cv := (evalBS1Word n v).2.2
    let α : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) ka *
        (((localizationScaleUnit n ^ (-(pa : ℤ)) : (Localization.Away n)ˣ) :
          Localization.Away n))
    let β : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) kt *
        (((localizationScaleUnit n ^ (-(pt : ℤ)) : (Localization.Away n)ˣ) :
          Localization.Away n))
    let ν₁ : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) ku *
        (((localizationScaleUnit n ^ (-(pu : ℤ)) : (Localization.Away n)ˣ) :
          Localization.Away n))
    let ν₂ : Localization.Away n :=
      algebraMap ℤ (Localization.Away n) kv *
        (((localizationScaleUnit n ^ (-(pv : ℤ)) : (Localization.Away n)ˣ) :
          Localization.Away n))
    have hu : PresentedGroup.mk {baumslagSolitarRelator 1 n} u = bsNormalForm hn0 ν₁ cu :=
      mk_eq_bsNormalForm_evalBS1Word hn0 u
    have hv : PresentedGroup.mk {baumslagSolitarRelator 1 n} v = bsNormalForm hn0 ν₂ cv :=
      mk_eq_bsNormalForm_evalBS1Word hn0 v
    have hψa : ψ (a 1 n) = bsNormalForm hn0 α ca := by
      rw [show ψ = bsEndoOfWords n wa wt h from rfl, bsEndoOfWords_a]
      exact mk_eq_bsNormalForm_evalBS1Word hn0 wa
    have hψt : ψ (t 1 n) = bsNormalForm hn0 β ct := by
      rw [show ψ = bsEndoOfWords n wa wt h from rfl, bsEndoOfWords_t]
      exact mk_eq_bsNormalForm_evalBS1Word hn0 wt
    change (if ka = 0 then decide ((1 - ct) ∣ (cv - cu))
      else if cu ≠ cv then false
      else decideExpLinearEq n
        (typeICoeffA n kt ku pa pt pu pv cu)
        (typeICoeffB n ka pa pt pu pv cu)
        (typeICoeffC n kt kv pa pt pu pv cu)) = true ↔
      RightTwistedConj ψ
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} u)
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} v)
    rw [hu, hv]
    rcases endomorphism_classification hn0 hn1 hnm1 ψ with ⟨α', β', hψ⟩ | ⟨β', c', hψ⟩
    · have ha_eq : bsNormalForm hn0 α ca = bsNormalForm hn0 α' 0 := by
        rw [← hψa, hψ, typeIEnd_a, bsNormalForm_def, zpow_zero, mul_one]
      have ht_eq : bsNormalForm hn0 β ct = bsNormalForm hn0 β' 1 := by
        rw [← hψt, hψ, typeIEnd_t_eq_bsNormalForm]
      obtain ⟨hα, -⟩ := (bsNormalForm_inj hn0).mp ha_eq
      obtain ⟨hβ, hct1⟩ := (bsNormalForm_inj hn0).mp ht_eq
      subst hα hβ
      by_cases hka0 : ka = 0
      · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hka0 h0, decide_eq_true_eq]
        have hα0 : α = 0 := by simp [α, hka0]
        rw [hψ, hα0, typeIEnd_zero_eq_typeIIEnd, rightTwistedConj_typeIIEnd_iff hn0, hct1]
      · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hka0, hψ]
        by_cases hcu : cu ≠ cv
        · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hcu h0]
          simp only [Bool.false_eq_true, false_iff]
          exact rightTwistedConj_typeIEnd_ne_exp hn0 α β ν₁ ν₂ hcu
        · have hceq : cu = cv := not_not.mp hcu
          rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hcu, hceq]
          rw [decideExpLinearEq_eq_true_iff hn0 hn1 hnm1]
          have hdioph := rightTwistedConj_typeIEnd_iff_diophantine hn0 hn1
            ka kt ku kv pa pt pu pv cv
          dsimp only at hdioph
          exact hdioph.symm
    · have ha_eq : bsNormalForm hn0 α ca = bsNormalForm hn0 0 0 := by
        rw [← hψa, hψ, typeIIEnd_a, bsNormalForm_one]
      have ht_eq : bsNormalForm hn0 β ct = bsNormalForm hn0 β' c' := by
        rw [← hψt, hψ, typeIIEnd_t_eq_bsNormalForm]
      obtain ⟨hα0, -⟩ := (bsNormalForm_inj hn0).mp ha_eq
      obtain ⟨hβ, hc'⟩ := (bsNormalForm_inj hn0).mp ht_eq
      subst hβ hc'
      have hka0 : ka = 0 := by
        have hrat := congrArg (localizationToRat hn0) hα0
        rw [map_mul, eq_intCast (algebraMap ℤ (Localization.Away n)) ka, localizationToRat_intCast,
          localizationToRat_scaleUnit_zpow, map_zero] at hrat
        have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn0
        have hk0 : (ka : ℚ) = 0 := (mul_eq_zero.mp hrat).resolve_right (zpow_ne_zero _ hnq)
        exact Int.cast_eq_zero.mp hk0
      rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hka0 h0, decide_eq_true_eq, hψ,
        rightTwistedConj_typeIIEnd_iff hn0]

private lemma primrec_freeGroup_zpow_const (k : ℤ) :
    Primrec (fun w : FreeGroup (Fin 2) ↦ w ^ k) := by
  induction k using Int.induction_on with
  | zero =>
    simpa only [zpow_zero] using Primrec.const (1 : FreeGroup (Fin 2))
  | succ m ih =>
    refine (FreeGroup.primrec₂_mul.comp ih Primrec.id).of_eq fun w ↦ ?_
    simp only [id_eq, zpow_add, zpow_one]
  | pred m ih =>
    refine (FreeGroup.primrec₂_mul.comp ih FreeGroup.primrec_inv).of_eq fun w ↦ ?_
    simp only [sub_eq_add_neg, zpow_add, zpow_neg_one]

/-- Constructive decidability of `IsBSEndoPair n wa wt` via `evalBS1Word`. -/
instance instDecidableIsBSEndoPair (n : ℤ) (wa wt : FreeGroup (Fin 2)) :
    Decidable (IsBSEndoPair n wa wt) :=
  if hn0 : n = 0 then
    decidable_of_iff ((evalBS1Word n (wt * wa * wt⁻¹ * wa ^ (-n))).2.2 = 0) (by
      rw [isBSEndoPair_iff_mk_eq_one, hn0]
      exact (mk_eq_one_zero_iff_evalBS1Word _).symm)
  else
    decidable_of_iff
      ((evalBS1Word n (wt * wa * wt⁻¹ * wa ^ (-n))).2.2 = 0 ∧
        (evalBS1Word n (wt * wa * wt⁻¹ * wa ^ (-n))).1 = 0)
      (by rw [← mk_eq_one_iff_evalBS1Word hn0, ← isBSEndoPair_iff_mk_eq_one])

/-- For every `n : ℤ`, `IsBSEndoPair n` is a primitive-recursive predicate on
`FreeGroup (Fin 2) × FreeGroup (Fin 2)`. -/
theorem primrecPred_isBSEndoPair (n : ℤ) :
    PrimrecPred fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦ IsBSEndoPair n p.1 p.2 := by
  have hword : Primrec fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      p.2 * p.1 * p.2⁻¹ * p.1 ^ (-n) :=
    FreeGroup.primrec₂_mul.comp
      (FreeGroup.primrec₂_mul.comp
        (FreeGroup.primrec₂_mul.comp Primrec.snd Primrec.fst)
        (FreeGroup.primrec_inv.comp Primrec.snd))
      ((primrec_freeGroup_zpow_const (-n)).comp Primrec.fst)
  exact ((primrecPred_mk_eq_one n).comp hword).of_eq fun p ↦
    (isBSEndoPair_iff_mk_eq_one n p.1 p.2).symm

/-- Canonical `Primcodable` encoding on valid endomorphism word pairs
`{p : FreeGroup (Fin 2) × FreeGroup (Fin 2) // IsBSEndoPair n p.1 p.2}`. -/
instance instPrimcodableBSEndoPair (n : ℤ) :
    Primcodable {p : FreeGroup (Fin 2) × FreeGroup (Fin 2) // IsBSEndoPair n p.1 p.2} :=
  Primcodable.subtype (primrecPred_isBSEndoPair n)

/-- **Solvability of the Endo-Twisted Conjugacy Problem (Subtype Endomorphism Input)**: for every
`n ≠ ±1`, right-twisted conjugacy in `BaumslagSolitar 1 n` is computable uniformly in valid
endomorphism word pairs `(wa, wt)` and element words `(u, v)`. -/
theorem computablePred_endoTwistedConj_bs (n : ℤ) (hn1 : n ≠ 1) (hnm1 : n ≠ -1) :
    ComputablePred fun q :
        {p : FreeGroup (Fin 2) × FreeGroup (Fin 2) // IsBSEndoPair n p.1 p.2} ×
          (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ↦
      RightTwistedConj (bsEndoOfWords n q.1.1.1 q.1.1.2 q.1.2)
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1)
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.2) := by
  have hval : Primrec fun q :
      {p : FreeGroup (Fin 2) × FreeGroup (Fin 2) // IsBSEndoPair n p.1 p.2} ×
        (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ↦ (q.1.1, q.2) :=
    (Primrec.subtype_val (hp := primrecPred_isBSEndoPair n)).comp Primrec.fst |>.pair Primrec.snd
  have hdec : PrimrecPred fun q :
      {p : FreeGroup (Fin 2) × FreeGroup (Fin 2) // IsBSEndoPair n p.1 p.2} ×
        (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ↦
      decideBSEndoTwistedConj n q.1.1.1 q.1.1.2 q.2.1 q.2.2 = true :=
    (Primrec.eq.comp ((primrec_decideBSEndoTwistedConj n).comp hval) (Primrec.const true)).of_eq
      fun _ ↦ Iff.rfl
  exact hdec.computablePred.of_eq fun q ↦
    decideBSEndoTwistedConj_eq_true_iff hn1 hnm1 q.1.1.1 q.1.1.2 q.2.1 q.2.2 q.1.2

/-- **Solvability of the Endo-Twisted Conjugacy Problem (Tuple Input)**: for every `n ≠ ±1`, the
combined validity-and-twisted-conjugacy predicate on `((wa, wt), (u, v))` is computable. -/
theorem computablePred_endoTwistedConj_tuple (n : ℤ) (hn1 : n ≠ 1) (hnm1 : n ≠ -1) :
    ComputablePred fun q :
        (FreeGroup (Fin 2) × FreeGroup (Fin 2)) × (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ↦
      IsBSEndoPair n q.1.1 q.1.2 ∧
        ∃ h : IsBSEndoPair n q.1.1 q.1.2,
          RightTwistedConj (bsEndoOfWords n q.1.1 q.1.2 h)
            (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.1)
            (PresentedGroup.mk {baumslagSolitarRelator 1 n} q.2.2) := by
  have hp1 : PrimrecPred fun q :
      (FreeGroup (Fin 2) × FreeGroup (Fin 2)) × (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ↦
      IsBSEndoPair n q.1.1 q.1.2 :=
    (primrecPred_isBSEndoPair n).comp Primrec.fst
  have hp2 : PrimrecPred fun q :
      (FreeGroup (Fin 2) × FreeGroup (Fin 2)) × (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ↦
      decideBSEndoTwistedConj n q.1.1 q.1.2 q.2.1 q.2.2 = true :=
    Primrec.eq.comp (primrec_decideBSEndoTwistedConj n) (Primrec.const true)
  refine (hp1.and hp2).computablePred.of_eq fun q ↦ ?_
  refine and_congr_right fun hpair ↦ ?_
  rw [decideBSEndoTwistedConj_eq_true_iff hn1 hnm1 q.1.1 q.1.2 q.2.1 q.2.2 hpair]
  exact ⟨fun hconj ↦ ⟨hpair, hconj⟩, fun ⟨_, hconj⟩ ↦ hconj⟩

/-- **Solvability of the Endo-Twisted Conjugacy Problem (Fixed Endomorphism)**: for every
`n ≠ ±1` and every endomorphism `ψ : BaumslagSolitar 1 n →* BaumslagSolitar 1 n`, the
`ψ`-twisted conjugacy predicate on `FreeGroup (Fin 2) × FreeGroup (Fin 2)` is computable. -/
theorem computablePred_rightTwistedConj_of_end (n : ℤ) (hn1 : n ≠ 1) (hnm1 : n ≠ -1)
    (ψ : BaumslagSolitar 1 n →* BaumslagSolitar 1 n) :
    ComputablePred fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      RightTwistedConj ψ
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} p.1)
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} p.2) := by
  obtain ⟨wa, wt, hpair, rfl⟩ := bsEndoOfWords_surjective n ψ
  have hdec : PrimrecPred fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      decideBSEndoTwistedConj n wa wt p.1 p.2 = true :=
    Primrec.eq.comp
      ((primrec_decideBSEndoTwistedConj n).comp ((Primrec.const (wa, wt)).pair Primrec.id))
      (Primrec.const true)
  exact hdec.computablePred.of_eq fun p ↦
    decideBSEndoTwistedConj_eq_true_iff hn1 hnm1 wa wt p.1 p.2 hpair

private lemma evalBS1Word_mk_reduce (n : ℤ) (L : List (Fin 2 × Bool)) :
    evalBS1Word n (FreeGroup.mk L) = evalBS1List n (FreeGroup.reduce L) := by
  rw [evalBS1Word_mk, FreeGroup.primReduce_eq_reduce]

/-- Positive and negative non-vacuity witnesses in the non-abelian group `BaumslagSolitar 1 2`
for both a non-surjective Type-I endomorphism (`a ↦ a^4, t ↦ t`) and a Type-II endomorphism
(`a ↦ 1, t ↦ a t^3`), including a witness separating `(1 - c) ∣ (d₂ - d₁)` from the unconstrained
Diophantine equation. -/
theorem endoTwistedConj_bs_two_witness :
    let wa₁ : FreeGroup (Fin 2) := (FreeGroup.of 0) ^ (4 : ℤ)
    let wt₁ : FreeGroup (Fin 2) := FreeGroup.of 1
    let wa₂ : FreeGroup (Fin 2) := 1
    let wt₂ : FreeGroup (Fin 2) := FreeGroup.of 0 * (FreeGroup.of 1) ^ (3 : ℤ)
    Nontrivial (BaumslagSolitar 1 2) ∧
      (∃ h₁ : IsBSEndoPair 2 wa₁ wt₁,
        RightTwistedConj (bsEndoOfWords 2 wa₁ wt₁ h₁)
          (PresentedGroup.mk {baumslagSolitarRelator 1 2} ((FreeGroup.of 0) ^ (3 : ℤ)))
          (PresentedGroup.mk {baumslagSolitarRelator 1 2} 1) ∧
        ¬ RightTwistedConj (bsEndoOfWords 2 wa₁ wt₁ h₁)
          (PresentedGroup.mk {baumslagSolitarRelator 1 2} (FreeGroup.of 0))
          (PresentedGroup.mk {baumslagSolitarRelator 1 2} 1)) ∧
      (∃ h₂ : IsBSEndoPair 2 wa₂ wt₂,
        RightTwistedConj (bsEndoOfWords 2 wa₂ wt₂ h₂)
          (PresentedGroup.mk {baumslagSolitarRelator 1 2} 1)
          (PresentedGroup.mk {baumslagSolitarRelator 1 2} ((FreeGroup.of 1) ^ (2 : ℤ))) ∧
        ¬ RightTwistedConj (bsEndoOfWords 2 wa₂ wt₂ h₂)
          (PresentedGroup.mk {baumslagSolitarRelator 1 2} 1)
          (PresentedGroup.mk {baumslagSolitarRelator 1 2} (FreeGroup.of 1))) := by
  intro wa₁ wt₁ wa₂ wt₂
  have hnt : Nontrivial (BaumslagSolitar 1 2) := wordNormalForm_witness.1
  have ha_of : FreeGroup.of (0 : Fin 2) = FreeGroup.mk [(0, true)] := rfl
  have ht_of : FreeGroup.of (1 : Fin 2) = FreeGroup.mk [(1, true)] := rfl
  have ha4 : wa₁ = FreeGroup.mk [(0, true), (0, true), (0, true), (0, true)] := by
    dsimp only [wa₁]
    rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, pow_succ, pow_succ, pow_succ, pow_one,
      ha_of]
    simp only [FreeGroup.mul_mk, List.cons_append, List.nil_append]
  have ha3 : (FreeGroup.of (0 : Fin 2)) ^ (3 : ℤ) =
      FreeGroup.mk [(0, true), (0, true), (0, true)] := by
    rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, pow_succ, pow_succ, pow_one, ha_of]
    simp only [FreeGroup.mul_mk, List.cons_append, List.nil_append]
  have ht2 : (FreeGroup.of (1 : Fin 2)) ^ (2 : ℤ) = FreeGroup.mk [(1, true), (1, true)] := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_succ, pow_one, ht_of]
    simp only [FreeGroup.mul_mk, List.cons_append, List.nil_append]
  have hwt2 : wt₂ = FreeGroup.mk [(0, true), (1, true), (1, true), (1, true)] := by
    dsimp only [wt₂]
    rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, pow_succ, pow_succ, pow_one, ha_of, ht_of]
    simp only [FreeGroup.mul_mk, List.cons_append, List.nil_append]
  have hwa2 : wa₂ = FreeGroup.mk [] := (FreeGroup.one_eq_mk).symm
  have h₁ : IsBSEndoPair 2 wa₁ wt₁ := by
    rw [isBSEndoPair_iff_mk_eq_one, mk_eq_one_iff_evalBS1Word (by decide)]
    have hrel : wt₁ * wa₁ * wt₁⁻¹ * wa₁ ^ (-2 : ℤ) =
        FreeGroup.mk ([(1, true), (0, true), (0, true), (0, true), (0, true), (1, false)] ++
          List.replicate 8 (0, false)) := by
      dsimp only [wt₁]
      rw [ht_of, ha4, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two]
      simp only [FreeGroup.mul_mk, FreeGroup.inv_mk, FreeGroup.invRev, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, Bool.not_true, List.map_cons,
        List.map_nil]
      rfl
    rw [hrel, evalBS1Word_mk_reduce]
    decide
  have h₂ : IsBSEndoPair 2 wa₂ wt₂ := by
    rw [isBSEndoPair_iff_mk_eq_one, mk_eq_one_iff_evalBS1Word (by decide)]
    have hrel : wt₂ * wa₂ * wt₂⁻¹ * wa₂ ^ (-2 : ℤ) = 1 := by simp [wa₂]
    rw [hrel, evalBS1Word_one]
    simp
  refine ⟨hnt, ⟨h₁, ?_, ?_⟩, ⟨h₂, ?_, ?_⟩⟩
  · rw [← decideBSEndoTwistedConj_eq_true_iff (by decide) (by decide) _ _ _ _ h₁]
    dsimp only [wt₁]
    rw [ha4, ht_of, ha3]
    simp only [decideBSEndoTwistedConj_def, evalBS1Word_mk_reduce, evalBS1Word_one]
    decide
  · rw [← decideBSEndoTwistedConj_eq_true_iff (by decide) (by decide) _ _ _ _ h₁]
    dsimp only [wt₁]
    rw [ha4, ht_of, ha_of]
    simp only [decideBSEndoTwistedConj_def, evalBS1Word_mk_reduce, evalBS1Word_one]
    decide
  · rw [← decideBSEndoTwistedConj_eq_true_iff (by decide) (by decide) _ _ _ _ h₂]
    dsimp only [wa₂]
    rw [hwt2, ht2]
    simp only [decideBSEndoTwistedConj_def, evalBS1Word_mk_reduce, evalBS1Word_one]
    decide
  · rw [← decideBSEndoTwistedConj_eq_true_iff (by decide) (by decide) _ _ _ _ h₂]
    dsimp only [wa₂]
    rw [hwt2, ht_of]
    simp only [decideBSEndoTwistedConj_def, evalBS1Word_mk_reduce, evalBS1Word_one]
    decide

end MainTheorem

end Papers.arxiv_2602_11031

end
