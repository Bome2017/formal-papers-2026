module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Geng, Wenyi Zhang, "Sensing with Random
   Signals: The Role of Time Sharing", arXiv:2605.31353 (v1), https://arxiv.org/abs/2605.31353v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ChoquetRepresentation
public import PaperLib.InformationTheory.ChannelCapacity.Defs

/-!
# Discrete Memoryless Symbol-Unaware ISAC Definitions (§II–III)

Canonical definitions and basic unfolding/evaluation API for the discrete memoryless
symbol-unaware ISAC model of `arXiv:2605.31353v1` (*Sensing with Random Signals: The Role of Time
Sharing*):

- **Channel marginals and block law (§II)**: communication marginal `commMarginal`, sensing
  marginal `sensMarginal`, induced state-to-sensing channel `sensingStateChannel`, and memoryless
  $n$-letter joint law `blockJointLaw` with coordinate projections `map_commOutput_blockJointLaw`
  and `map_sensCoord_blockJointLaw`.
- **Operational metrics and achievability (§II)**: single-letter rates `commRate` and `sensRate`,
  block-code coordinate input marginals `codeInputMarginal`, averaged symbol-unaware sensing
  performance `avgBlockSensing`, and operational achievable pair predicate `IsAchievableISACPair`.
- **Single-letter region and upper concave envelope (§III)**: time-shared conditional mutual
  informations `condCommMutualInfo` and `condSensMutualInfo`, binary time-sharing single-letter
  region `singleLetterISACRegion` (`|Q| ≤ 2`), single-mode operating set `singleModeISACSet`,
  maximum single-mode sensing `maxSingleModeSens`, single-mode frontier `singleModeFrontierFn`, and
  upper concave envelope `upperConcaveFrontier`.

## Main declarations

- `Papers.arxiv_2605_31353.commMarginal`, `Papers.arxiv_2605_31353.sensMarginal`,
  `Papers.arxiv_2605_31353.sensingStateChannel`, `Papers.arxiv_2605_31353.blockJointLaw`.
- `Papers.arxiv_2605_31353.commRate`, `Papers.arxiv_2605_31353.sensRate`,
  `Papers.arxiv_2605_31353.codeInputMarginal`, `Papers.arxiv_2605_31353.avgBlockSensing`,
  `Papers.arxiv_2605_31353.IsAchievableISACPair`.
- `Papers.arxiv_2605_31353.condCommMutualInfo`, `Papers.arxiv_2605_31353.condSensMutualInfo`,
  `Papers.arxiv_2605_31353.singleLetterISACRegion`,
  `Papers.arxiv_2605_31353.singleModeISACSet`,
  `Papers.arxiv_2605_31353.maxSingleModeSens`,
  `Papers.arxiv_2605_31353.singleModeFrontierFn`,
  `Papers.arxiv_2605_31353.upperConcaveFrontier`.

## Source correspondence

`full_v1.tex` (`arXiv:2605.31353v1`):
- §II (L90–137): system model, marginals, block codes, averaged sensing performance, achievability.
- §III (L139–215): single-letter region `\label{eq:region_main}`, single-mode set `\mathcal{A}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_31353

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory Set

section DiscreteISAC

variable {X S Y V : Type*}

/-- Communication marginal channel $W_c(y \mid x) = \sum_{s,v} P_S(s) W(y, v \mid x, s)$
induced by a state distribution `pS` and joint transition kernel `W`. -/
def commMarginal (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) :
    DiscreteChannel X Y :=
  fun x ↦ pS.bind fun s ↦ (W (x, s)).map Prod.fst

/-- Definitional unfolding of `commMarginal`. -/
lemma commMarginal_def (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) :
    commMarginal pS W = fun x ↦ pS.bind fun s ↦ (W (x, s)).map Prod.fst := by
  rfl

/-- Pointwise evaluation of `commMarginal` on finite state and sensing alphabets. -/
@[simp] theorem commMarginal_apply [Fintype S] [Fintype V] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (x : X) (y : Y) :
    commMarginal pS W x y = ∑ s : S, pS s * ∑ v : V, W (x, s) (y, v) := by
  classical
  rw [commMarginal_def, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [PMF.map_apply, _root_.tsum_prod', _root_.tsum_comm, tsum_fintype]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [tsum_eq_single y (fun _ h ↦ by simp [h.symm])]
  simp

/-- Sensing marginal channel $W_s(v \mid x, s) = \sum_y W(y, v \mid x, s)$. -/
def sensMarginal (W : DiscreteChannel (X × S) (Y × V)) : DiscreteChannel (X × S) V :=
  fun xs ↦ (W xs).map Prod.snd

/-- Definitional unfolding of `sensMarginal`. -/
lemma sensMarginal_def (W : DiscreteChannel (X × S) (Y × V)) :
    sensMarginal W = fun xs ↦ (W xs).map Prod.snd := by
  rfl

/-- Pointwise evaluation of `sensMarginal` on finite communication output alphabets. -/
@[simp] theorem sensMarginal_apply [Fintype Y] (W : DiscreteChannel (X × S) (Y × V))
    (x : X) (s : S) (v : V) :
    sensMarginal W (x, s) v = ∑ y : Y, W (x, s) (y, v) := by
  classical
  rw [sensMarginal_def, PMF.map_apply, _root_.tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [tsum_eq_single v (fun _ h ↦ by simp [h.symm])]
  simp

/-- Effective channel from state $S$ to sensing observation $V$ induced by fixing an input
distribution `pX : PMF X`: $P_{V|S}(v \mid s) = \sum_x P_X(x) W_s(v \mid x, s)$. -/
def sensingStateChannel (pX : PMF X) (Ws : DiscreteChannel (X × S) V) :
    DiscreteChannel S V :=
  fun s ↦ pX.bind fun x ↦ Ws (x, s)

/-- Definitional unfolding of `sensingStateChannel`. -/
lemma sensingStateChannel_def (pX : PMF X) (Ws : DiscreteChannel (X × S) V) :
    sensingStateChannel pX Ws = fun s ↦ pX.bind fun x ↦ Ws (x, s) := by
  rfl

/-- Pointwise evaluation of `sensingStateChannel` on a finite input alphabet `X`. -/
@[simp] theorem sensingStateChannel_apply [Fintype X] (pX : PMF X)
    (Ws : DiscreteChannel (X × S) V) (s : S) (v : V) :
    sensingStateChannel pX Ws s v = ∑ x : X, pX x * Ws (x, s) v := by
  rw [sensingStateChannel_def, PMF.bind_apply, tsum_fintype]

/-- Linearity of `sensingStateChannel` under convex mixtures of input distributions. -/
theorem sensingStateChannel_mix {a b : ℝ≥0} (hab : a + b = 1) (p₁ p₂ : PMF X)
    (Ws : DiscreteChannel (X × S) V) :
    sensingStateChannel (p₁.mix hab p₂) Ws =
      channelMix hab (sensingStateChannel p₁ Ws) (sensingStateChannel p₂ Ws) := by
  ext s v
  simp only [sensingStateChannel_def, PMF.bind_apply, PMF.mix_apply, channelMix_apply, add_mul,
    mul_assoc, tsum_add, ENNReal.tsum_mul_left]

/-- Exact $n$-letter memoryless joint law $P(s^n, y^n, v^n \mid x^n) = \prod_{i} P_S(s_i)
W(y_i, v_i \mid x_i, s_i)$ on `(Fin n → S) × (Fin n → Y) × (Fin n → V)`. -/
def blockJointLaw (n : ℕ) (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V))
    (x : Fin n → X) : PMF ((Fin n → S) × (Fin n → Y) × (Fin n → V)) :=
  (PMF.pi fun i : Fin n ↦ pS.bind fun s ↦ (W (x i, s)).map fun yv ↦ (s, yv)).map
    fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2.1, fun i ↦ (w i).2.2)

/-- Definitional unfolding of `blockJointLaw`. -/
lemma blockJointLaw_def (n : ℕ) (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V))
    (x : Fin n → X) :
    blockJointLaw n pS W x =
      (PMF.pi fun i : Fin n ↦ pS.bind fun s ↦ (W (x i, s)).map fun yv ↦ (s, yv)).map
        fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2.1, fun i ↦ (w i).2.2) := by
  rfl

private lemma single_letter_state_joint_apply (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (x : X) (s : S) (y : Y) (v : V) :
    (pS.bind fun s' ↦ (W (x, s')).map fun yv ↦ (s', yv)) (s, (y, v)) =
      pS s * W (x, s) (y, v) := by
  classical
  rw [PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.map_apply, tsum_eq_single (y, v)]
    · simp
    · intro yv hy; simp [hy.symm]
  · intro s' hs'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun yv ↦ by simp [hs'.symm], mul_zero]

/-- Product factorization of `blockJointLaw n pS W x` at any tuple `(s, y, v)`. -/
@[simp] theorem blockJointLaw_apply (n : ℕ) (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (x : Fin n → X)
    (s : Fin n → S) (y : Fin n → Y) (v : Fin n → V) :
    blockJointLaw n pS W x (s, y, v) = ∏ i : Fin n, pS (s i) * W (x i, s i) (y i, v i) := by
  classical
  let e : (Fin n → S × Y × V) ≃ (Fin n → S) × (Fin n → Y) × (Fin n → V) :=
    { toFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2.1, fun i ↦ (w i).2.2)
      invFun := fun z i ↦ (z.1 i, z.2.1 i, z.2.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [blockJointLaw_def]
  change ((PMF.pi fun i : Fin n ↦ pS.bind fun s' ↦ (W (x i, s')).map fun yv ↦ (s', yv)).map e)
    (s, y, v) = _
  rw [PMF.map_apply, tsum_eq_single (e.symm (s, y, v))]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.pi_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact single_letter_state_joint_apply pS W (x i) (s i) (y i) (v i)
  · intro w hw
    have hne : (s, y, v) ≠ e w := fun h ↦ hw (e.eq_symm_apply.mpr h.symm)
    simp [hne]

private lemma tsum_fin_prod {α : Type*} :
    ∀ (n : ℕ) (f : Fin n → α → ℝ≥0∞),
      (∑' w : Fin n → α, ∏ i : Fin n, f i (w i)) = ∏ i : Fin n, ∑' u : α, f i u
  | 0, f => by simp
  | n + 1, f => by
      let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun w ↦ (w 0, fun i ↦ w i.succ)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
          right_inv := fun w ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
      rw [← e.tsum_eq, _root_.tsum_prod']
      have hterm : ∀ (a : α) (v : Fin n → α),
          (∏ i : Fin (n + 1), f i (e (a, v) i)) =
            f 0 a * ∏ i : Fin n, f i.succ (v i) := fun a v ↦ by
        rw [Fin.prod_univ_succ]; rfl
      simp_rw [hterm, ENNReal.tsum_mul_left, tsum_fin_prod n (fun i ↦ f i.succ)]
      have hmul :
          (∑' a : α, f 0 a * ∏ i : Fin n, ∑' u : α, f i.succ u) =
            (∑' a : α, f 0 a) * ∏ i : Fin n, ∑' u : α, f i.succ u :=
        ENNReal.tsum_mul_right
      rw [hmul]
      exact (Fin.prod_univ_succ (fun i ↦ ∑' u : α, f i u)).symm

/-- Projecting `blockJointLaw n pS W x` onto the communication output `Y^n` recovers the
memoryless extension `dmcExtend n (commMarginal pS W) x`. -/
theorem map_commOutput_blockJointLaw (n : ℕ) (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (x : Fin n → X) :
    (blockJointLaw n pS W x).map (fun z ↦ z.2.1) = dmcExtend n (commMarginal pS W) x := by
  classical
  let q : ∀ i : Fin n, PMF (S × Y × V) := fun i ↦
    pS.bind fun s ↦ (W (x i, s)).map fun yv ↦ (s, yv)
  have hpi : (PMF.pi q).map (fun w i ↦ (w i).2.1) =
      PMF.pi (fun i ↦ (q i).map fun u ↦ u.2.1) := by
    ext y
    rw [PMF.map_apply, PMF.pi_apply]
    have hsum :
        (∑' a : Fin n → S × Y × V, if y = fun i ↦ (a i).2.1 then PMF.pi q a else 0) =
        ∑' w : Fin n → S × Y × V, ∏ i : Fin n, if y i = (w i).2.1 then q i (w i) else 0 := by
      refine tsum_congr fun w ↦ ?_
      by_cases hy : y = fun i ↦ (w i).2.1
      · simp [hy, PMF.pi_apply]
      · have hne : ∃ i : Fin n, y i ≠ (w i).2.1 := by
          by_contra hall; push Not at hall; exact hy (funext hall)
        obtain ⟨i, hi⟩ := hne
        simp only [hy, ↓reduceIte]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    have hsum' :
        (∑' a : Fin n → S × Y × V,
          @ite ℝ≥0∞ (y = fun i ↦ (a i).2.1) (Classical.propDecidable _) (PMF.pi q a) 0) =
        ∑' w : Fin n → S × Y × V, ∏ i : Fin n, if y i = (w i).2.1 then q i (w i) else 0 := by
      refine (tsum_congr fun w ↦ ?_).trans hsum
      split_ifs <;> rfl
    rw [hsum', tsum_fin_prod n (fun i u ↦ if y i = u.2.1 then q i u else 0)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PMF.map_apply]
  rw [blockJointLaw_def, PMF.map_comp]
  change (PMF.pi q).map (fun w i ↦ (w i).2.1) = dmcExtend n (commMarginal pS W) x
  rw [hpi, dmcExtend_apply]
  congr 1; funext i
  rw [show q i = pS.bind fun s ↦ (W (x i, s)).map fun yv ↦ (s, yv) from rfl,
    PMF.map_bind, commMarginal_def]
  congr 1; funext s
  rw [PMF.map_comp]; rfl

/-- Projecting `blockJointLaw n pS W x` onto coordinate `i` of `(S^n, V^n)` yields the single-letter
state-sensing joint law `pS.bind (fun s ↦ (sensMarginal W (x i, s)).map (Prod.mk s))`. -/
theorem map_sensCoord_blockJointLaw (n : ℕ) (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (x : Fin n → X) (i : Fin n) :
    (blockJointLaw n pS W x).map (fun z ↦ (z.1 i, z.2.2 i)) =
      pS.bind fun s ↦ (sensMarginal W (x i, s)).map (Prod.mk s) := by
  classical
  let q : ∀ j : Fin n, PMF (S × Y × V) := fun j ↦
    pS.bind fun s ↦ (W (x j, s)).map fun yv ↦ (s, yv)
  have heval : (PMF.pi q).map (fun w ↦ w i) = q i := by
    let eqv : ((S × Y × V) × ∀ j : {j // j ≠ i}, S × Y × V) ≃ ∀ j : Fin n, S × Y × V :=
      (Equiv.piSplitAt i (fun _ ↦ S × Y × V)).symm
    ext a
    rw [PMF.map_apply, ← eqv.tsum_eq, _root_.tsum_prod']
    have hprod : ∀ (b : S × Y × V) (g : ∀ j : {j // j ≠ i}, S × Y × V),
        PMF.pi q (eqv (b, g)) = q i b * PMF.pi (fun j : {j // j ≠ i} ↦ q j.1) g := fun b g ↦ by
      rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi : eqv (b, g) i = b := by simp [eqv, Equiv.piSplitAt_symm_apply]
      rw [hi]; congr 1
      rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
      let esub : ↥(Finset.univ.erase i) ≃ {j : Fin n // j ≠ i} :=
        { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
          invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← esub.symm.prod_comp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : eqv (b, g) j.1 = g j := by simp [eqv, Equiv.piSplitAt_symm_apply, j.2]
      simpa [esub] using congrArg (q j.1) hj
    have hrow : ∀ b : S × Y × V,
        (∑' g : ∀ j : {j // j ≠ i}, S × Y × V,
          @ite ℝ≥0∞ (a = eqv (b, g) i) (Classical.propDecidable _) (PMF.pi q (eqv (b, g))) 0) =
          if a = b then q i b else 0 := fun b ↦ by
      have hi : ∀ g, eqv (b, g) i = b := fun g ↦ by simp [eqv, Equiv.piSplitAt_symm_apply]
      have hite : ∀ g, (@ite ℝ≥0∞ (a = eqv (b, g) i) (Classical.propDecidable _)
          (PMF.pi q (eqv (b, g))) 0) = if a = b then q i b * PMF.pi (fun j ↦ q j.1) g else 0 := by
        intro g
        simp only [hi g]
        split_ifs
        · exact hprod b g
        · rfl
      simp_rw [hite]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
      · simp [hab]
    refine (tsum_congr fun b ↦ (tsum_congr fun g ↦ by split_ifs <;> rfl).trans (hrow b)).trans ?_
    rw [tsum_eq_single a]
    · simp
    · intro b hb; simp [hb.symm]
  rw [blockJointLaw_def, PMF.map_comp]
  have hcomp : ((fun z : (Fin n → S) × (Fin n → Y) × (Fin n → V) ↦ (z.1 i, z.2.2 i)) ∘
      fun w : Fin n → S × Y × V ↦ (fun j ↦ (w j).1, fun j ↦ (w j).2.1, fun j ↦ (w j).2.2)) =
      (fun u : S × Y × V ↦ (u.1, u.2.2)) ∘ (fun w : Fin n → S × Y × V ↦ w i) := rfl
  rw [hcomp, ← PMF.map_comp, heval]
  dsimp only [q]
  rw [PMF.map_bind]
  congr 1; funext s
  rw [PMF.map_comp, sensMarginal_def, PMF.map_comp]
  rfl

section MetricsAndRegion

/-- Single-letter communication mutual information $R(P_X) = I(X; Y)$ (in bits) under `pS` and
`W`. -/
def commRate [Fintype X] [Fintype Y] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (pX : PMF X) : ℝ :=
  channelMutualInfo pX (commMarginal pS W)

/-- Definitional unfolding of `commRate`. -/
lemma commRate_def [Fintype X] [Fintype Y] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (pX : PMF X) :
    commRate pS W pX = channelMutualInfo pX (commMarginal pS W) := by
  rfl

/-- Nonnegativity of `commRate`. -/
theorem commRate_nonneg [Fintype X] [Fintype Y] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (pX : PMF X) :
    0 ≤ commRate pS W pX := by
  rw [commRate_def]; exact channelMutualInfo_nonneg pX _

/-- Single-letter symbol-unaware sensing mutual information $D(P_X) = I(S; V)$ (in bits) under
state distribution `pS` and sensing marginal `Ws`. -/
def sensRate [Fintype S] [Fintype V] (pS : PMF S)
    (Ws : DiscreteChannel (X × S) V) (pX : PMF X) : ℝ :=
  channelMutualInfo pS (sensingStateChannel pX Ws)

/-- Definitional unfolding of `sensRate`. -/
lemma sensRate_def [Fintype S] [Fintype V] (pS : PMF S)
    (Ws : DiscreteChannel (X × S) V) (pX : PMF X) :
    sensRate pS Ws pX = channelMutualInfo pS (sensingStateChannel pX Ws) := by
  rfl

/-- Nonnegativity of `sensRate`. -/
theorem sensRate_nonneg [Fintype S] [Fintype V] (pS : PMF S)
    (Ws : DiscreteChannel (X × S) V) (pX : PMF X) :
    0 ≤ sensRate pS Ws pX := by
  rw [sensRate_def]; exact channelMutualInfo_nonneg pS _

/-- Upper bound `sensRate pS Ws pX ≤ Real.logb 2 (Fintype.card S)`. -/
theorem sensRate_le_logb_card [Fintype S] [Fintype V] (pS : PMF S)
    (Ws : DiscreteChannel (X × S) V) (pX : PMF X) :
    sensRate pS Ws pX ≤ Real.logb 2 (Fintype.card S) := by
  rw [sensRate_def]; exact channelMutualInfo_le_logb_card_left pS _

/-- Input marginal $P_{X_i}^{(n)}$ at coordinate `i` induced by uniform choice of message over
`Fin M` in block code `C` (when `0 < M`). -/
def codeInputMarginal {n M : ℕ} (hM : 0 < M) (C : ChannelBlockCode X Y n M)
    (i : Fin n) : PMF X :=
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  (PMF.uniformFintype (Fin M)).map fun m ↦ C.encoder m i

/-- Definitional unfolding of `codeInputMarginal`. -/
lemma codeInputMarginal_def {n M : ℕ} (hM : 0 < M) (C : ChannelBlockCode X Y n M)
    (i : Fin n) :
    codeInputMarginal hM C i =
      let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
      (PMF.uniformFintype (Fin M)).map fun m ↦ C.encoder m i := by
  rfl

/-- Pointwise evaluation of `codeInputMarginal`. -/
@[simp] theorem codeInputMarginal_apply [DecidableEq X] {n M : ℕ} (hM : 0 < M)
    (C : ChannelBlockCode X Y n M) (i : Fin n) (x : X) :
    (codeInputMarginal hM C i x).toReal =
      (M : ℝ)⁻¹ * ((Finset.univ.filter fun m : Fin M ↦ C.encoder m i = x).card : ℝ) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [codeInputMarginal_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun m _ ↦ by
      split_ifs <;> [exact (PMF.uniformFintype (Fin M)).apply_ne_top m; simp]]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin]
  simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  have heq :
      (∑ m : Fin M,
        @ite ℝ (x = C.encoder m i) (Classical.propDecidable _) (M : ℝ)⁻¹ 0) =
      ∑ m : Fin M, if C.encoder m i = x then (M : ℝ)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [eq_comm (a := x)]
  refine (Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> rfl).trans (heq.trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Averaged single-letter symbol-unaware sensing performance $D_n(f_n) = \frac{1}{n}
\sum_{i=1}^n D(P_{X_i}^{(n)})$ of a block code `C` (`0` if `n = 0` or `M = 0`). -/
def avgBlockSensing [Fintype S] [Fintype V] {n M : ℕ} (pS : PMF S)
    (Ws : DiscreteChannel (X × S) V) (C : ChannelBlockCode X Y n M) : ℝ :=
  if hM : 0 < M then
    if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, sensRate pS Ws (codeInputMarginal hM C i)
  else 0

/-- Definitional unfolding of `avgBlockSensing`. -/
lemma avgBlockSensing_def [Fintype S] [Fintype V] {n M : ℕ} (pS : PMF S)
    (Ws : DiscreteChannel (X × S) V) (C : ChannelBlockCode X Y n M) :
    avgBlockSensing pS Ws C =
      if hM : 0 < M then
        if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ i : Fin n, sensRate pS Ws (codeInputMarginal hM C i)
      else 0 := by
  rfl

/-- Evaluation of `avgBlockSensing` when `0 < n` and `0 < M`. -/
theorem avgBlockSensing_of_pos [Fintype S] [Fintype V] {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (pS : PMF S) (Ws : DiscreteChannel (X × S) V) (C : ChannelBlockCode X Y n M) :
    avgBlockSensing pS Ws C =
      (n : ℝ)⁻¹ * ∑ i : Fin n, sensRate pS Ws (codeInputMarginal hM C i) := by
  rw [avgBlockSensing_def]
  simp [hM, hn.ne']

/-- Nonnegativity of `avgBlockSensing`. -/
theorem avgBlockSensing_nonneg [Fintype S] [Fintype V] {n M : ℕ} (pS : PMF S)
    (Ws : DiscreteChannel (X × S) V) (C : ChannelBlockCode X Y n M) :
    0 ≤ avgBlockSensing pS Ws C := by
  rw [avgBlockSensing_def]
  split_ifs with hM hn
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ sensRate_nonneg pS Ws _)
  · exact le_rfl

/-- Cardinality upper bound `avgBlockSensing pS Ws C ≤ Real.logb 2 (Fintype.card S)`. -/
theorem avgBlockSensing_le_logb_card [Fintype S] [Fintype V] {n M : ℕ} [Nonempty S]
    (pS : PMF S) (Ws : DiscreteChannel (X × S) V) (C : ChannelBlockCode X Y n M) :
    avgBlockSensing pS Ws C ≤ Real.logb 2 (Fintype.card S) := by
  have hlog : 0 ≤ Real.logb 2 (Fintype.card S) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := S))
  rw [avgBlockSensing_def]
  split_ifs with hM hn
  · exact hlog
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, sensRate pS Ws (codeInputMarginal hM C i)
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, Real.logb 2 (Fintype.card S) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ sensRate_le_logb_card pS Ws _) (inv_nonneg.mpr hn_pos.le)
      _ = Real.logb 2 (Fintype.card S) := by
          simp [hn_pos.ne']
  · exact hlog

/-- A communication--sensing pair `(R, D)` is achievable if `0 ≤ R`, `0 ≤ D`, and there exist
`(n, M n)` block codes with `1 ≤ M n`, `R ≤ log₂(M n) / n` (for `n ≥ 1`), vanishing average block
decoding error across `commMarginal pS W`, and `D ≤ liminf_{n → ∞} avgBlockSensing pS Ws (C n)`. -/
def IsAchievableISACPair [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (R D : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ D ∧
    ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
      (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ avgBlockError (commMarginal pS W) (C n))
        Filter.atTop (nhds 0) ∧
      D ≤ Filter.liminf (fun n ↦ avgBlockSensing pS (sensMarginal W) (C n)) Filter.atTop

/-- Definitional unfolding of `IsAchievableISACPair`. -/
lemma isAchievableISACPair_def [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (R D : ℝ) :
    IsAchievableISACPair pS W R D ↔
      0 ≤ R ∧ 0 ≤ D ∧
        ∃ (M : ℕ → ℕ) (C : ∀ n, ChannelBlockCode X Y n (M n)),
          (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
          Filter.Tendsto (fun n ↦ avgBlockError (commMarginal pS W) (C n))
            Filter.atTop (nhds 0) ∧
          D ≤ Filter.liminf (fun n ↦ avgBlockSensing pS (sensMarginal W) (C n)) Filter.atTop :=
  Iff.rfl

/-- Time-shared communication conditional mutual information $I(X; Y \mid Q) =
\sum_q P_Q(q) R(P_{X|Q=q})$. -/
def condCommMutualInfo [Fintype X] [Fintype Y] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) {Q : Type*} [Fintype Q] (pQ : PMF Q)
    (pXgQ : Q → PMF X) : ℝ :=
  ∑ q : Q, (pQ q).toReal * commRate pS W (pXgQ q)

/-- Definitional unfolding of `condCommMutualInfo`. -/
lemma condCommMutualInfo_def [Fintype X] [Fintype Y] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) {Q : Type*} [Fintype Q] (pQ : PMF Q)
    (pXgQ : Q → PMF X) :
    condCommMutualInfo pS W pQ pXgQ = ∑ q : Q, (pQ q).toReal * commRate pS W (pXgQ q) := by
  rfl

/-- Time-shared symbol-unaware sensing conditional mutual information $I(S; V \mid Q) =
\sum_q P_Q(q) D(P_{X|Q=q})$. -/
def condSensMutualInfo [Fintype S] [Fintype V] (pS : PMF S)
    (Ws : DiscreteChannel (X × S) V) {Q : Type*} [Fintype Q] (pQ : PMF Q) (pXgQ : Q → PMF X) : ℝ :=
  ∑ q : Q, (pQ q).toReal * sensRate pS Ws (pXgQ q)

/-- Definitional unfolding of `condSensMutualInfo`. -/
lemma condSensMutualInfo_def [Fintype S] [Fintype V] (pS : PMF S)
    (Ws : DiscreteChannel (X × S) V) {Q : Type*} [Fintype Q] (pQ : PMF Q) (pXgQ : Q → PMF X) :
    condSensMutualInfo pS Ws pQ pXgQ = ∑ q : Q, (pQ q).toReal * sensRate pS Ws (pXgQ q) := by
  rfl

/-- Single-letter communication--sensing region $\mathcal{C}$ using binary time sharing
(`|Q| ≤ 2`, represented over `Fin 2`). -/
def singleLetterISACRegion [Fintype X] [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | ∃ (pQ : PMF (Fin 2)) (pXgQ : Fin 2 → PMF X),
    0 ≤ z.1 ∧ z.1 ≤ condCommMutualInfo pS W pQ pXgQ ∧
    0 ≤ z.2 ∧ z.2 ≤ condSensMutualInfo pS (sensMarginal W) pQ pXgQ}

/-- Membership characterization for `singleLetterISACRegion`. -/
@[simp] theorem mem_singleLetterISACRegion_iff [Fintype X] [Fintype S] [Fintype Y] [Fintype V]
    (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) (z : ℝ × ℝ) :
    z ∈ singleLetterISACRegion pS W ↔
      ∃ (pQ : PMF (Fin 2)) (pXgQ : Fin 2 → PMF X),
        0 ≤ z.1 ∧ z.1 ≤ condCommMutualInfo pS W pQ pXgQ ∧
        0 ≤ z.2 ∧ z.2 ≤ condSensMutualInfo pS (sensMarginal W) pQ pXgQ := Iff.rfl

/-- Set of single-mode operating points $\mathcal{A} = \{(R(P_X), D(P_X)) : P_X \in
\mathcal{P}(\mathcal{X})\} \subset \mathbb{R}^2$. -/
def singleModeISACSet [Fintype X] [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) : Set (ℝ × ℝ) :=
  Set.range fun pX : PMF X ↦ (commRate pS W pX, sensRate pS (sensMarginal W) pX)

/-- Membership characterization for `singleModeISACSet`. -/
@[simp] theorem mem_singleModeISACSet_iff [Fintype X] [Fintype S] [Fintype Y] [Fintype V]
    (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) (z : ℝ × ℝ) :
    z ∈ singleModeISACSet pS W ↔
      ∃ pX : PMF X, (commRate pS W pX, sensRate pS (sensMarginal W) pX) = z := Iff.rfl

/-- Maximum single-mode sensing value $D_{\max} = \sup_{P_X} D(P_X)$. -/
def maxSingleModeSens [Fintype S] [Fintype V] (pS : PMF S)
    (Ws : DiscreteChannel (X × S) V) : ℝ :=
  sSup (Set.range fun pX : PMF X ↦ sensRate pS Ws pX)

/-- Definitional unfolding of `maxSingleModeSens`. -/
lemma maxSingleModeSens_def [Fintype S] [Fintype V] (pS : PMF S)
    (Ws : DiscreteChannel (X × S) V) :
    maxSingleModeSens pS Ws = sSup (Set.range fun pX : PMF X ↦ sensRate pS Ws pX) := by
  rfl

/-- Single-mode communication--sensing frontier function at sensing level `D`:
$f_0(D) = \sup \{ R(P_X) : D \le D(P_X) \}$ (with downward closure on `[0, D_max]`). -/
def singleModeFrontierFn [Fintype X] [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (D : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ pX : PMF X, r = commRate pS W pX ∧ D ≤ sensRate pS (sensMarginal W) pX}

/-- Definitional unfolding of `singleModeFrontierFn`. -/
lemma singleModeFrontierFn_def [Fintype X] [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (D : ℝ) :
    singleModeFrontierFn pS W D =
      sSup {r : ℝ | ∃ pX : PMF X, r = commRate pS W pX ∧ D ≤ sensRate pS (sensMarginal W) pX} := by
  rfl

/-- Upper concave envelope of the single-mode frontier evaluated on `[0, maxSingleModeSens]`. -/
def upperConcaveFrontier [Fintype X] [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (D : ℝ) : ℝ :=
  if hD : D ∈ Set.Icc 0 (maxSingleModeSens pS (sensMarginal W)) then
    Convex.upperConcaveEnvelope (Set.Icc 0 (maxSingleModeSens pS (sensMarginal W)))
      (fun z ↦ singleModeFrontierFn pS W z.1) ⟨D, hD⟩
  else 0

/-- Definitional unfolding of `upperConcaveFrontier`. -/
lemma upperConcaveFrontier_def [Fintype X] [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) (D : ℝ) :
    upperConcaveFrontier pS W D =
      if hD : D ∈ Set.Icc 0 (maxSingleModeSens pS (sensMarginal W)) then
        Convex.upperConcaveEnvelope (Set.Icc 0 (maxSingleModeSens pS (sensMarginal W)))
          (fun z ↦ singleModeFrontierFn pS W z.1) ⟨D, hD⟩
      else 0 := by
  rfl

/-- Evaluation of `upperConcaveFrontier` inside `[0, maxSingleModeSens]`. -/
theorem upperConcaveFrontier_of_mem [Fintype X] [Fintype S] [Fintype Y] [Fintype V] (pS : PMF S)
    (W : DiscreteChannel (X × S) (Y × V)) {D : ℝ}
    (hD : D ∈ Set.Icc 0 (maxSingleModeSens pS (sensMarginal W))) :
    upperConcaveFrontier pS W D =
      Convex.upperConcaveEnvelope (Set.Icc 0 (maxSingleModeSens pS (sensMarginal W)))
        (fun z ↦ singleModeFrontierFn pS W z.1) ⟨D, hD⟩ := by
  rw [upperConcaveFrontier_def, dite_eq_left hD]

/-- Outside `[0, maxSingleModeSens]`, `upperConcaveFrontier` evaluates to `0`. -/
theorem upperConcaveFrontier_of_notMem [Fintype X] [Fintype S] [Fintype Y] [Fintype V]
    (pS : PMF S) (W : DiscreteChannel (X × S) (Y × V)) {D : ℝ}
    (hD : D ∉ Set.Icc 0 (maxSingleModeSens pS (sensMarginal W))) :
    upperConcaveFrontier pS W D = 0 := by
  rw [upperConcaveFrontier_def, dite_eq_right hD]

end MetricsAndRegion

end DiscreteISAC

end Papers.arxiv_2605_31353

end
