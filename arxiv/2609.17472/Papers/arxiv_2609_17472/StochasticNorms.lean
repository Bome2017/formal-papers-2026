module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import PaperLib.Probability.Process.KolmogorovChentsov
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
public import TauCeti.Probability.Process.Predictable.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
/-! # Mixed Bochner–Hölder Process Norms and Quantitative Kolmogorov–Chentsov Embedding

Mixed Bochner and pathwise Hölder process norms on `[0, T]`, quantitative Kolmogorov–Chentsov
embedding, and global adapted continuous modification (`\label{subsec:notation}`,
`\label{prop:X_ct_holder_Lp}`, `\label{cor:path_dependent_Lp}`, `\label{thm:SVE_holder_Lp_bound}`).
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2609_17472
open MeasureTheory ProbabilityTheory Set Filter TauCeti
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology BoundedContinuousFunction
section ProcessNorms
variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
  {P : Measure Ω} {X Y : ℝ≥0 → Ω → E}
/-- Extended `C^0([0, T]; L^p(Ω; E))` norm `⨆ t ∈ [0, T], eLpNorm (X t) p P` in `ℝ≥0∞`. -/
def eC0LpNorm (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p T : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Icc (0 : ℝ≥0) T.toNNReal, eLpNorm (X t) (ENNReal.ofReal p) P
/-- Definitional formula for `eC0LpNorm`. -/
theorem eC0LpNorm_def (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p T : ℝ) : eC0LpNorm P X p T =
    ⨆ t ∈ Set.Icc (0 : ℝ≥0) T.toNNReal, eLpNorm (X t) (ENNReal.ofReal p) P := rfl
/-- Real-valued `C^0([0, T]; L^p(Ω; E))` norm `(eC0LpNorm P X p T).toReal`. -/
def c0LpNorm (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p T : ℝ) : ℝ := (eC0LpNorm P X p T).toReal
/-- Definitional formula for `c0LpNorm`. -/
theorem c0LpNorm_def (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p T : ℝ) :
    c0LpNorm P X p T = (eC0LpNorm P X p T).toReal := rfl
/-- Nonnegativity of `c0LpNorm`. -/
theorem c0LpNorm_nonneg (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p T : ℝ) :
    0 ≤ c0LpNorm P X p T := ENNReal.toReal_nonneg
/-- Pointwise bound `eLpNorm (X t) p P ≤ eC0LpNorm P X p T` for `t ≤ T.toNNReal`. -/
theorem eLpNorm_le_eC0LpNorm {p T : ℝ} {t : ℝ≥0} (ht : t ≤ T.toNNReal) :
    eLpNorm (X t) (ENNReal.ofReal p) P ≤ eC0LpNorm P X p T :=
  le_biSup (fun s ↦ eLpNorm (X s) (ENNReal.ofReal p) P) ⟨zero_le, ht⟩
/-- Pointwise real `L^p` bound `(eLpNorm (X t) p P).toReal ≤ c0LpNorm P X p T` when finite. -/
theorem toReal_eLpNorm_le_c0LpNorm {p T : ℝ} (hfin : eC0LpNorm P X p T < ⊤) {t : ℝ≥0}
    (ht : t ≤ T.toNNReal) : (eLpNorm (X t) (ENNReal.ofReal p) P).toReal ≤ c0LpNorm P X p T :=
  ENNReal.toReal_mono hfin.ne (eLpNorm_le_eC0LpNorm ht)
/-- When `eC0LpNorm P X p T < ⊤`, `c0LpNorm` equals the real `sSup` on `Set.Icc 0 T.toNNReal`. -/
theorem c0LpNorm_eq_sSup {p T : ℝ} (hfin : eC0LpNorm P X p T < ⊤) :
    c0LpNorm P X p T = sSup ((fun t : ℝ≥0 ↦ (eLpNorm (X t) (ENNReal.ofReal p) P).toReal) ''
      Set.Icc 0 T.toNNReal) := by
  let f : ℝ≥0 → ℝ := fun t ↦ (eLpNorm (X t) (ENNReal.ofReal p) P).toReal
  have hbdd : BddAbove (f '' Set.Icc 0 T.toNNReal) :=
    ⟨c0LpNorm P X p T, by rintro _ ⟨t, ht, rfl⟩; exact toReal_eLpNorm_le_c0LpNorm hfin ht.2⟩
  refine le_antisymm ?_ (csSup_le ((Set.nonempty_Icc.mpr zero_le).image f)
    fun _ ⟨t, ht, hq⟩ ↦ hq ▸ toReal_eLpNorm_le_c0LpNorm hfin ht.2)
  have hle : eC0LpNorm P X p T ≤ ENNReal.ofReal (sSup (f '' Set.Icc 0 T.toNNReal)) := iSup₂_le
    fun t ht ↦ ENNReal.ofReal_toReal ((eLpNorm_le_eC0LpNorm ht.2).trans_lt hfin).ne ▸
      ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨t, ht, rfl⟩)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal
    (le_trans ENNReal.toReal_nonneg (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)))
/-- Upper-bound criterion for `eC0LpNorm` and `c0LpNorm` from uniform `MemLp` bounds on `[0, T]`. -/
theorem eC0LpNorm_le_and_c0LpNorm_le {p T M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t ≤ T.toNNReal,
    MemLp (X t) (ENNReal.ofReal p) P ∧ (eLpNorm (X t) (ENNReal.ofReal p) P).toReal ≤ M) :
    eC0LpNorm P X p T ≤ ENNReal.ofReal M ∧ c0LpNorm P X p T ≤ M := by
  have he : eC0LpNorm P X p T ≤ ENNReal.ofReal M := iSup₂_le fun t ht ↦ ENNReal.ofReal_toReal
    (hbound t ht.2).1.eLpNorm_ne_top ▸ ENNReal.ofReal_le_ofReal (hbound t ht.2).2
  exact ⟨he, (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hM)⟩
/-- Triangle inequality for `eC0LpNorm` and `c0LpNorm` when `1 ≤ p`. -/
theorem c0LpNorm_add_le {p T : ℝ} (hp : 1 ≤ p)
    (hX : eC0LpNorm P X p T < ⊤) (hY : eC0LpNorm P Y p T < ⊤) :
    eC0LpNorm P (X + Y) p T ≤ eC0LpNorm P X p T + eC0LpNorm P Y p T ∧
      c0LpNorm P (X + Y) p T ≤ c0LpNorm P X p T + c0LpNorm P Y p T := by
  have he : eC0LpNorm P (X + Y) p T ≤ eC0LpNorm P X p T + eC0LpNorm P Y p T := iSup₂_le fun _ ht ↦
    (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans
      (add_le_add (eLpNorm_le_eC0LpNorm ht.2) (eLpNorm_le_eC0LpNorm ht.2))
  exact ⟨he, (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX.ne, hY.ne⟩) he).trans_eq
    (ENNReal.toReal_add hX.ne hY.ne)⟩
/-- Extended `C^β([0, T]; L^p(Ω; E))` seminorm in `ℝ≥0∞`. -/
def eHolderLpSeminorm (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p β T : ℝ) : ℝ≥0∞ :=
  ⨆ (s ∈ Set.Icc (0 : ℝ≥0) T.toNNReal) (t ∈ Set.Icc (0 : ℝ≥0) T.toNNReal) (_ : s < t),
    eLpNorm (X t - X s) (ENNReal.ofReal p) P / ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ β)
/-- Definitional formula for `eHolderLpSeminorm`. -/
theorem eHolderLpSeminorm_def (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p β T : ℝ) :
    eHolderLpSeminorm P X p β T = ⨆ (s ∈ Set.Icc (0 : ℝ≥0) T.toNNReal)
      (t ∈ Set.Icc (0 : ℝ≥0) T.toNNReal) (_ : s < t),
      eLpNorm (X t - X s) (ENNReal.ofReal p) P / ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ β) := rfl
/-- Extended `C^β([0, T]; L^p(Ω; E))` norm `eC0LpNorm + eHolderLpSeminorm` in `ℝ≥0∞`. -/
def eHolderLpNorm (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p β T : ℝ) : ℝ≥0∞ :=
  eC0LpNorm P X p T + eHolderLpSeminorm P X p β T
/-- Definitional formula for `eHolderLpNorm`. -/
theorem eHolderLpNorm_def (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p β T : ℝ) :
    eHolderLpNorm P X p β T = eC0LpNorm P X p T + eHolderLpSeminorm P X p β T := rfl
/-- Real-valued `C^β([0, T]; L^p(Ω; E))` seminorm `(eHolderLpSeminorm P X p β T).toReal`. -/
def holderLpSeminorm (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p β T : ℝ) : ℝ :=
  (eHolderLpSeminorm P X p β T).toReal
/-- Definitional formula for `holderLpSeminorm`. -/
theorem holderLpSeminorm_def (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p β T : ℝ) :
    holderLpSeminorm P X p β T = (eHolderLpSeminorm P X p β T).toReal := rfl
/-- Real-valued `C^β([0, T]; L^p(Ω; E))` norm `c0LpNorm + holderLpSeminorm`. -/
def holderLpNorm (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p β T : ℝ) : ℝ :=
  c0LpNorm P X p T + holderLpSeminorm P X p β T
/-- Definitional formula for `holderLpNorm`. -/
theorem holderLpNorm_def (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p β T : ℝ) :
    holderLpNorm P X p β T = c0LpNorm P X p T + holderLpSeminorm P X p β T := rfl
/-- When `eHolderLpNorm P X p β T < ⊤`, `(eHolderLpNorm P X p β T).toReal = holderLpNorm`. -/
theorem toReal_eHolderLpNorm {p β T : ℝ} (hfin : eHolderLpNorm P X p β T < ⊤) :
    (eHolderLpNorm P X p β T).toReal = holderLpNorm P X p β T := by
  rw [eHolderLpNorm_def, holderLpNorm_def, c0LpNorm_def, holderLpSeminorm_def]
  exact ENNReal.toReal_add (le_self_add.trans_lt hfin).ne (le_add_self.trans_lt hfin).ne
/-- Pointwise increment `eLpNorm` bound from `eHolderLpSeminorm`. -/
theorem eLpNorm_sub_le_eHolderLpSeminorm_mul {p β T : ℝ} {s t : ℝ≥0} (hst : s < t)
    (ht : t ≤ T.toNNReal) : eLpNorm (X t - X s) (ENNReal.ofReal p) P ≤
      eHolderLpSeminorm P X p β T * ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ β) := by
  have hpos := Real.rpow_pos_of_pos (sub_pos.mpr (by exact_mod_cast hst : (s : ℝ) < t)) β
  rw [← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
  exact le_iSup₂_of_le s ⟨zero_le, hst.le.trans ht⟩
    (le_iSup₂_of_le t ⟨zero_le, ht⟩ (le_iSup_of_le hst le_rfl))
/-- Introduction rule for `eHolderLpNorm < ⊤` and `holderLpNorm ≤ M₀ + M₁`. -/
theorem eHolderLpNorm_lt_top_and_holderLpNorm_le {p β T M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hpt : ∀ t ≤ T.toNNReal,
      MemLp (X t) (ENNReal.ofReal p) P ∧ (eLpNorm (X t) (ENNReal.ofReal p) P).toReal ≤ M₀)
    (hinc : ∀ s t : ℝ≥0, s < t → t ≤ T.toNNReal →
      (eLpNorm (X t - X s) (ENNReal.ofReal p) P).toReal ≤ M₁ * ((t : ℝ) - (s : ℝ)) ^ β) :
    eHolderLpNorm P X p β T < ⊤ ∧ holderLpNorm P X p β T ≤ M₀ + M₁ := by
  obtain ⟨he0, hc0⟩ := eC0LpNorm_le_and_c0LpNorm_le hM₀ hpt
  have he1 : eHolderLpSeminorm P X p β T ≤ ENNReal.ofReal M₁ :=
    iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ iSup_le fun hst ↦ by
      have hpos := Real.rpow_pos_of_pos (sub_pos.mpr (by exact_mod_cast hst : (s : ℝ) < t)) β
      rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hM₁,
        ← ENNReal.ofReal_toReal ((hpt t ht.2).1.sub (hpt s hs.2).1).eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal (hinc s t hst ht.2)
  exact ⟨ENNReal.add_lt_top.mpr ⟨he0.trans_lt ENNReal.ofReal_lt_top,
    he1.trans_lt ENNReal.ofReal_lt_top⟩, add_le_add hc0
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top he1).trans_eq (ENNReal.toReal_ofReal hM₁))⟩
/-- Modification invariance of `eC0LpNorm`, `eHolderLpNorm`, and `holderLpNorm`. -/
theorem eHolderLpNorm_congr_ae (hXY : ∀ t : ℝ≥0, X t =ᵐ[P] Y t) (p β T : ℝ) :
    eC0LpNorm P X p T = eC0LpNorm P Y p T ∧ eHolderLpNorm P X p β T = eHolderLpNorm P Y p β T ∧
      holderLpNorm P X p β T = holderLpNorm P Y p β T := by
  have hc0 : eC0LpNorm P X p T = eC0LpNorm P Y p T :=
    iSup_congr fun t ↦ iSup_congr fun _ ↦ eLpNorm_congr_ae (hXY t)
  have hsem : eHolderLpSeminorm P X p β T = eHolderLpSeminorm P Y p β T := iSup_congr fun s ↦
    iSup_congr fun _ ↦ iSup_congr fun t ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ by
      rw [eLpNorm_congr_ae ((hXY t).sub (hXY s))]
  exact ⟨hc0, by rw [eHolderLpNorm_def, eHolderLpNorm_def, hc0, hsem], by
    rw [holderLpNorm_def, holderLpNorm_def, c0LpNorm_def, c0LpNorm_def, holderLpSeminorm_def,
      holderLpSeminorm_def, hc0, hsem]⟩
/-- Extended pathwise `C^ν([0, T]; E)` norm of `t ↦ X t ω` in `ℝ≥0∞`. -/
def ePathHolderNorm (X : ℝ≥0 → Ω → E) (ν T : ℝ) (ω : Ω) : ℝ≥0∞ :=
  (⨆ t ∈ Set.Icc (0 : ℝ≥0) T.toNNReal, ‖X t ω‖ₑ) +
    eHolderNorm ν.toNNReal (fun t : Set.Icc (0 : ℝ≥0) T.toNNReal ↦ X t.1 ω)
/-- Definitional formula for `ePathHolderNorm`. -/
theorem ePathHolderNorm_def (X : ℝ≥0 → Ω → E) (ν T : ℝ) (ω : Ω) :
    ePathHolderNorm X ν T ω = (⨆ t ∈ Set.Icc (0 : ℝ≥0) T.toNNReal, ‖X t ω‖ₑ) +
      eHolderNorm ν.toNNReal (fun t : Set.Icc (0 : ℝ≥0) T.toNNReal ↦ X t.1 ω) := rfl
private lemma ePathHolderNorm_eq_countable_iSup {ν T : ℝ} {ω : Ω}
    (hc : Continuous (fun t ↦ X t ω)) :
    let _ : Nonempty (Set.Icc (0 : ℝ≥0) T.toNNReal) := ⟨⟨0, le_rfl, zero_le⟩⟩
    let d := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ≥0) T.toNNReal)
    ePathHolderNorm X ν T ω = (⨆ n : ℕ, ‖X (d n).1 ω‖ₑ) + ⨆ (m : ℕ) (n : ℕ) (_ : d m ≠ d n),
      ‖X (d m).1 ω - X (d n).1 ω‖ₑ / edist (d m) (d n) ^ (ν.toNNReal : ℝ) := by
  let I := Set.Icc (0 : ℝ≥0) T.toNNReal; let _ : Nonempty I := ⟨⟨0, le_rfl, zero_le⟩⟩
  intro _ d; let r : ℝ≥0 := ν.toNNReal; let g : I → E := fun t ↦ X t.1 ω
  have hg : Continuous g := hc.comp continuous_subtype_val
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq I
  have hsup : (⨆ t ∈ I, ‖X t ω‖ₑ) = ⨆ n : ℕ, ‖g (d n)‖ₑ := by
    rw [iSup_subtype']; have hcl : IsClosed {t : I | ‖g t‖ₑ ≤ ⨆ n : ℕ, ‖g (d n)‖ₑ} :=
      isClosed_le (ENNReal.continuous_coe.comp hg.nnNorm) continuous_const
    have huniv := hd.closure_eq ▸ hcl.closure_subset_iff.mpr
      (by rintro _ ⟨n, rfl⟩; exact le_iSup (fun k : ℕ ↦ ‖g (d k)‖ₑ) n)
    exact le_antisymm (iSup_le fun t ↦ huniv (Set.mem_univ t))
      (iSup_le fun n ↦ le_iSup (fun t : I ↦ ‖g t‖ₑ) (d n))
  have hhold : eHolderNorm r g =
      ⨆ (m : ℕ) (n : ℕ) (_ : d m ≠ d n), ‖g (d m) - g (d n)‖ₑ / edist (d m) (d n) ^ (r : ℝ) := by
    set K : ℝ≥0∞ := ⨆ (m : ℕ) (n : ℕ) (_ : d m ≠ d n),
      ‖g (d m) - g (d n)‖ₑ / edist (d m) (d n) ^ (r : ℝ)
    refine le_antisymm ?_ (iSup_le fun m ↦ iSup_le fun n ↦ iSup_le fun hmn ↦ le_iInf₂ fun C hC ↦ by
      rw [← eDist_eq_eNorm_sub, ENNReal.div_le_iff (ENNReal.rpow_pos (edist_pos.mpr hmn)
        (edist_lt_top _ _).ne).ne' (ENNReal.rpow_ne_top_of_nonneg r.coe_nonneg
          (edist_lt_top _ _).ne)]; exact hC (d m) (d n))
    by_cases hK : K = ⊤; · simp [hK]
    have hrhs (z w : I) : K * edist z w ^ (r : ℝ) =
        ENNReal.ofReal ((K.toNNReal : ℝ) * dist z w ^ (r : ℝ)) := by
      nth_rw 1 [← ENNReal.coe_toNNReal hK]
      rw [← ENNReal.ofReal_coe_nnreal, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg
        r.coe_nonneg, ENNReal.ofReal_mul NNReal.zero_le_coe]
    have hpair_cl : IsClosed {q : I × I |
        dist (g q.1) (g q.2) ≤ (K.toNNReal : ℝ) * dist q.1 q.2 ^ (r : ℝ)} :=
      isClosed_le ((hg.comp continuous_fst).dist (hg.comp continuous_snd)) (continuous_const.mul
        ((continuous_fst.dist continuous_snd).rpow_const fun _ ↦ Or.inr r.coe_nonneg))
    have hpair_sub : Set.range (Prod.map d d) ⊆
        {q : I × I | dist (g q.1) (g q.2) ≤ (K.toNNReal : ℝ) * dist q.1 q.2 ^ (r : ℝ)} := by
      rintro _ ⟨⟨m, n⟩, rfl⟩; by_cases hmn : d m = d n
      · change dist (g (d m)) (g (d n)) ≤ _; rw [hmn, dist_self]; positivity
      · have hle : ‖g (d m) - g (d n)‖ₑ ≤ K * edist (d m) (d n) ^ (r : ℝ) :=
          (ENNReal.div_le_iff (ENNReal.rpow_pos (edist_pos.mpr hmn) (edist_lt_top _ _).ne).ne'
            (ENNReal.rpow_ne_top_of_nonneg r.coe_nonneg (edist_lt_top _ _).ne)).mp
            (le_iSup_of_le m (le_iSup_of_le n (le_iSup_of_le hmn le_rfl)))
        rw [← eDist_eq_eNorm_sub, edist_dist, hrhs] at hle
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    have hpair_all := (hd.prodMap hd).closure_eq ▸ hpair_cl.closure_subset_iff.mpr hpair_sub
    refine (HolderWith.eHolderNorm_le (C := K.toNNReal) fun x y ↦ ?_).trans_eq
      (ENNReal.coe_toNNReal hK)
    rw [ENNReal.coe_toNNReal hK, edist_dist, hrhs]
    exact ENNReal.ofReal_le_ofReal (hpair_all (Set.mem_univ (x, y)))
  rw [ePathHolderNorm_def, hsup, hhold]
/-- Measurability of `ePathHolderNorm X ν T` from continuous paths and measurable marginals. -/
theorem measurable_ePathHolderNorm [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (hm : ∀ t, Measurable (X t)) (ν T : ℝ) :
    Measurable (ePathHolderNorm X ν T) := by
  let _ : Nonempty (Set.Icc (0 : ℝ≥0) T.toNNReal) := ⟨⟨0, le_rfl, zero_le⟩⟩
  let d := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ≥0) T.toNNReal)
  have hfn : ePathHolderNorm X ν T = fun ω ↦ (⨆ n : ℕ, ‖X (d n).1 ω‖ₑ) + ⨆ (m : ℕ) (n : ℕ)
      (_ : d m ≠ d n), ‖X (d m).1 ω - X (d n).1 ω‖ₑ / edist (d m) (d n) ^ (ν.toNNReal : ℝ) :=
    funext fun ω ↦ ePathHolderNorm_eq_countable_iSup (hc ω)
  rw [hfn]; refine (Measurable.iSup fun n ↦ (hm _).eNorm).add
    (Measurable.iSup fun m ↦ Measurable.iSup fun n ↦ ?_)
  by_cases hmn : d m ≠ d n
  · simp only [iSup_pos hmn]; exact (((hm _).sub (hm _)).eNorm).div_const _
  · simp [hmn]
/-- `AEMeasurable` property of `ePathHolderNorm X ν T` from `AEStronglyMeasurable` marginals. -/
theorem aemeasurable_ePathHolderNorm (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hm : ∀ t, AEStronglyMeasurable (X t) P) (ν T : ℝ) :
    AEMeasurable (ePathHolderNorm X ν T) P := by
  let _ : Nonempty (Set.Icc (0 : ℝ≥0) T.toNNReal) := ⟨⟨0, le_rfl, zero_le⟩⟩
  let d := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ≥0) T.toNNReal)
  have hfn : ePathHolderNorm X ν T = fun ω ↦ (⨆ n : ℕ, ‖X (d n).1 ω‖ₑ) + ⨆ (m : ℕ) (n : ℕ)
      (_ : d m ≠ d n), ‖X (d m).1 ω - X (d n).1 ω‖ₑ / edist (d m) (d n) ^ (ν.toNNReal : ℝ) :=
    funext fun ω ↦ ePathHolderNorm_eq_countable_iSup (hc ω)
  rw [hfn]; refine (AEMeasurable.iSup fun n ↦ (hm _).eNorm).add
    (AEMeasurable.iSup fun m ↦ AEMeasurable.iSup fun n ↦ ?_)
  by_cases hmn : d m ≠ d n
  · simp only [iSup_pos hmn]; exact (((hm _).sub (hm _)).eNorm).div_const _
  · simp [hmn]
/-- Bridge from `ePathHolderNorm` to `TauCeti.HolderSpace` and the difference-quotient `sSup`. -/
theorem ePathHolderNorm_lt_top_and_toReal_eq [NormedSpace ℝ E] {ν T : ℝ} {ω : Ω}
    (hT : 0 < T) (hν : 0 < ν)
    (hH : MemHolder ν.toNNReal (fun t : Set.Icc (0 : ℝ≥0) T.toNNReal ↦ X t.1 ω)) :
    let I := Set.Icc (0 : ℝ≥0) T.toNNReal
    let bcf : I →ᵇ E := BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ X t.1 ω, hH.holderWith.continuous (Real.toNNReal_pos.mpr hν)⟩
    let hHbcf : MemHolder ν.toNNReal (bcf : I → E) := hH
    ePathHolderNorm X ν T ω < ⊤ ∧ (ePathHolderNorm X ν T ω).toReal =
      ‖TauCeti.HolderSpace.ofBoundedContinuousFunction bcf hHbcf‖ ∧
      (ePathHolderNorm X ν T ω).toReal = sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Icc 0 T.toNNReal) +
        sSup {q : ℝ | ∃ s ∈ Set.Icc (0 : ℝ≥0) T.toNNReal, ∃ t ∈ Set.Icc (0 : ℝ≥0) T.toNNReal,
          s < t ∧ q = ‖X t ω - X s ω‖ / ((t : ℝ) - (s : ℝ)) ^ ν} := by
  intro I bcf hHbcf; let g : I → E := fun t ↦ X t.1 ω
  have hsup_eq : (⨆ t ∈ I, ‖X t ω‖ₑ) = ENNReal.ofReal ‖bcf‖ := by
    have hle : (⨆ t ∈ I, ‖X t ω‖ₑ) ≤ ENNReal.ofReal ‖bcf‖ := iSup₂_le fun t ht ↦
      ofReal_norm (X t ω) ▸ ENNReal.ofReal_le_ofReal (bcf.norm_coe_le_norm ⟨t, ht⟩)
    have hfin := hle.trans_lt ENNReal.ofReal_lt_top
    refine le_antisymm hle (ENNReal.ofReal_toReal hfin.ne ▸ ENNReal.ofReal_le_ofReal
      ((BoundedContinuousFunction.norm_le ENNReal.toReal_nonneg).mpr fun t ↦ ?_))
    rw [← ENNReal.toReal_ofReal (norm_nonneg (bcf t)), ofReal_norm]
    exact ENNReal.toReal_mono hfin.ne (le_biSup (fun s ↦ ‖X s ω‖ₑ) t.2)
  have hfin : ePathHolderNorm X ν T ω < ⊤ := by
    rw [ePathHolderNorm_def, hsup_eq]; exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, hH.eHolderNorm_lt_top⟩
  have htoReal_hsp : (ePathHolderNorm X ν T ω).toReal =
      ‖TauCeti.HolderSpace.ofBoundedContinuousFunction bcf hHbcf‖ := by
    rw [ePathHolderNorm_def, hsup_eq,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hH.eHolderNorm_ne_top,
      ENNReal.toReal_ofReal (norm_nonneg bcf), TauCeti.HolderSpace.norm_def,
      TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
      show (bcf : I → E) = g from rfl, ← hH.coe_nnHolderNorm_eq_eHolderNorm, ENNReal.coe_toReal]
  have hbcf_sup : ‖bcf‖ = sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' I) := by
    have hbdd : BddAbove ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' I) :=
      ⟨‖bcf‖, by rintro _ ⟨t, ht, rfl⟩; exact bcf.norm_coe_le_norm ⟨t, ht⟩⟩
    exact le_antisymm ((BoundedContinuousFunction.norm_le
        (le_trans (norm_nonneg _) (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩))).mpr
        fun t ↦ le_csSup hbdd ⟨t.1, t.2, rfl⟩) (csSup_le ((Set.nonempty_Icc.mpr zero_le).image _)
          fun _ ⟨t, ht, hq⟩ ↦ hq ▸ bcf.norm_coe_le_norm ⟨t, ht⟩)
  let Q := {q : ℝ | ∃ s ∈ I, ∃ t ∈ I, s < t ∧ q = ‖X t ω - X s ω‖ / ((t : ℝ) - (s : ℝ)) ^ ν}
  have hQ_ne : Q.Nonempty := ⟨‖X T.toNNReal ω - X 0 ω‖ / ((T.toNNReal : ℝ) - (0 : ℝ)) ^ ν,
    0, ⟨le_rfl, zero_le⟩, T.toNNReal, ⟨zero_le, le_rfl⟩, Real.toNNReal_pos.mpr hT, rfl⟩
  have hed {a b : I} (hab : a.1 < b.1) (c : ℝ≥0) :
      edist (g a) (g b) ≤ (c : ℝ≥0∞) * edist a b ^ (ν.toNNReal : ℝ) ↔
        ‖X b.1 ω - X a.1 ω‖ / ((b.1 : ℝ) - (a.1 : ℝ)) ^ ν ≤ (c : ℝ) := by
    have hpos := Real.rpow_pos_of_pos (sub_pos.mpr (by exact_mod_cast hab : (a.1 : ℝ) < b.1)) ν
    have hdist : dist a b = (b.1 : ℝ) - (a.1 : ℝ) := by
      change dist a.1 b.1 = _
      rw [NNReal.dist_eq, abs_of_neg (sub_neg.mpr (by exact_mod_cast hab)), neg_sub]
    rw [edist_dist, dist_comm (g a), dist_eq_norm, edist_dist, hdist, Real.coe_toNNReal ν hν.le,
      ENNReal.ofReal_rpow_of_pos (sub_pos.mpr (by exact_mod_cast hab)), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul NNReal.zero_le_coe,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg NNReal.zero_le_coe hpos.le), div_le_iff₀ hpos]
  have hQ_le : ∀ q ∈ Q, q ≤ (nnHolderNorm ν.toNNReal g : ℝ) := by
    rintro q ⟨s, hs, t, ht, hst, rfl⟩; exact (hed hst _).mp (hH.holderWith ⟨s, hs⟩ ⟨t, ht⟩)
  have hQ_bdd : BddAbove Q := ⟨nnHolderNorm ν.toNNReal g, hQ_le⟩
  have hnn_sup : 0 ≤ sSup Q := by
    obtain ⟨_, s, _, t, _, hst, rfl⟩ := hQ_ne
    exact le_trans (div_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (sub_nonneg.mpr (by exact_mod_cast hst.le)) ν))
      (le_csSup hQ_bdd ⟨_, ‹_›, _, ‹_›, hst, rfl⟩)
  have hhold_sup : (nnHolderNorm ν.toNNReal g : ℝ) = sSup Q := by
    refine le_antisymm ?_ (csSup_le hQ_ne hQ_le)
    have hC : HolderWith (NNReal.mk (sSup Q) hnn_sup) ν.toNNReal g := fun x y ↦ by
      rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
      · exact (hed hlt _).mpr (le_csSup hQ_bdd ⟨x.1, x.2, y.1, y.2, hlt, rfl⟩)
      · simp [Subtype.ext heq]
      · rw [edist_comm (g x), edist_comm x y]
        exact (hed hgt _).mpr (le_csSup hQ_bdd ⟨y.1, y.2, x.1, x.2, hgt, rfl⟩)
    exact_mod_cast hC.nnholderNorm_le
  refine ⟨hfin, htoReal_hsp, ?_⟩; rw [htoReal_hsp, TauCeti.HolderSpace.norm_def,
    TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction, hbcf_sup]
  exact congrArg (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' I) + ·) hhold_sup
/-- Extended `L^p(Ω; C^ν([0, T]; E))` norm `(∫⁻ ω, ePathHolderNorm X ν T ω ^ p ∂P) ^ (1 / p)`. -/
def eLpHolderNorm (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ν T : ℝ) : ℝ≥0∞ :=
  (∫⁻ ω, ePathHolderNorm X ν T ω ^ p ∂P) ^ (1 / p)
/-- Definitional formula for `eLpHolderNorm`. -/
theorem eLpHolderNorm_def (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ν T : ℝ) :
    eLpHolderNorm P X p ν T = (∫⁻ ω, ePathHolderNorm X ν T ω ^ p ∂P) ^ (1 / p) := rfl
/-- Real-valued `L^p(Ω; C^ν([0, T]; E))` norm `(eLpHolderNorm P X p ν T).toReal`. -/
def lpHolderNorm (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ν T : ℝ) : ℝ :=
  (eLpHolderNorm P X p ν T).toReal
/-- Definitional formula for `lpHolderNorm`. -/
theorem lpHolderNorm_def (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ν T : ℝ) :
    lpHolderNorm P X p ν T = (eLpHolderNorm P X p ν T).toReal := rfl
/-- Real Bochner integral representation of `lpHolderNorm` when `0 < p` and `< ⊤`. -/
theorem lpHolderNorm_eq_rpow_integral {p ν T : ℝ} (hp : 0 < p)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω)) (hm : ∀ t, AEStronglyMeasurable (X t) P)
    (hfin : eLpHolderNorm P X p ν T < ⊤) :
    lpHolderNorm P X p ν T = (∫ ω, (ePathHolderNorm X ν T ω).toReal ^ p ∂P) ^ (1 / p) := by
  have haem := aemeasurable_ePathHolderNorm hc hm ν T
  have hint_lt : ∫⁻ ω, ePathHolderNorm X ν T ω ^ p ∂P < ⊤ := by
    by_contra hge; rw [not_lt_top_iff] at hge
    rw [eLpHolderNorm_def, hge, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hfin
    exact lt_irrefl _ hfin
  have hae_eq : (fun ω ↦ ENNReal.ofReal ((ePathHolderNorm X ν T ω).toReal ^ p)) =ᵐ[P]
      fun ω ↦ ePathHolderNorm X ν T ω ^ p := by
    filter_upwards [ae_lt_top' (haem.pow_const p) hint_lt.ne] with ω hω
    have hω' : ePathHolderNorm X ν T ω ≠ ⊤ := fun ht ↦ by
      rw [ht, ENNReal.top_rpow_of_pos hp] at hω; exact lt_irrefl _ hω
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hω']
  have hint_real : Integrable (fun ω ↦ (ePathHolderNorm X ν T ω).toReal ^ p) P :=
    ⟨(haem.ennreal_toReal.pow_const p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦
        Real.rpow_nonneg ENNReal.toReal_nonneg p)).mpr (lintegral_congr_ae hae_eq ▸ hint_lt)⟩
  rw [lpHolderNorm_def, eLpHolderNorm_def, ← ENNReal.toReal_rpow,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p)
      hint_real.aestronglyMeasurable, lintegral_congr_ae hae_eq]
/-- Extended `L^p(Ω; L^q((0, T); E))` norm in `ℝ≥0∞`. -/
def eLpLqNorm (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p q T : ℝ) : ℝ≥0∞ :=
  (∫⁻ ω, eLpNorm (fun u : ℝ ↦ X u.toNNReal ω) (ENNReal.ofReal q)
    (volume.restrict (Set.Ioo 0 T)) ^ p ∂P) ^ (1 / p)
/-- Definitional formula for `eLpLqNorm`. -/
theorem eLpLqNorm_def (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p q T : ℝ) :
    eLpLqNorm P X p q T = (∫⁻ ω, eLpNorm (fun u : ℝ ↦ X u.toNNReal ω) (ENNReal.ofReal q)
      (volume.restrict (Set.Ioo 0 T)) ^ p ∂P) ^ (1 / p) := rfl
/-- Real-valued `L^p(Ω; L^q((0, T); E))` norm `(eLpLqNorm P X p q T).toReal`. -/
def lpLqNorm (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p q T : ℝ) : ℝ := (eLpLqNorm P X p q T).toReal
/-- Definitional formula for `lpLqNorm`. -/
theorem lpLqNorm_def (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p q T : ℝ) :
    lpLqNorm P X p q T = (eLpLqNorm P X p q T).toReal := rfl
/-- Minkowski's integral inequality bridge for `eLpLqNorm` (`1 ≤ q ≤ p`). -/
theorem eLpLqNorm_le_lintegral_eLpNorm [SFinite P] {p q T : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hX : AEStronglyMeasurable (fun z : Ω × ℝ ↦ X z.2.toNNReal z.1)
      (P.prod (volume.restrict (Set.Ioo 0 T)))) : eLpLqNorm P X p q T ≤
      (∫⁻ u in Set.Ioo 0 T, eLpNorm (X u.toNNReal) (ENNReal.ofReal p) P ^ q) ^ (1 / q) := by
  let μT := volume.restrict (Set.Ioo 0 T)
  have hq0 : 0 < q := zero_lt_one.trans_le hq; have hp0 : 0 < p := hq0.trans_le hqp
  have hL : ∀ᵐ ω ∂P, eLpNorm (fun u : ℝ ↦ X u.toNNReal ω) (ENNReal.ofReal q) μT ^ p =
      (∫⁻ u, ‖X u.toNNReal ω‖ₑ ^ q ∂μT) ^ (p / q) := by
    filter_upwards [hX.prodMk_left] with ω hω
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hω, ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul,
      one_div_mul_eq_div]
  have hR : (fun u ↦ (∫⁻ ω, (‖X u.toNNReal ω‖ₑ ^ q) ^ (p / q) ∂P) ^ (1 / (p / q))) =ᵐ[μT]
      fun u ↦ eLpNorm (X u.toNNReal) (ENNReal.ofReal p) P ^ q := by
    filter_upwards [(hX.comp_measurePreserving Measure.measurePreserving_swap).prodMk_left]
      with u (hu : AEStronglyMeasurable (X u.toNNReal) P)
    simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq0.ne']
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hu, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_div,
      one_div_mul_eq_div]
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := P) (ν := μT)
    (f := fun ω u ↦ ‖X u.toNNReal ω‖ₑ ^ q) (hX.eNorm.pow_const q) ((one_le_div hq0).mpr hqp)
  have hpow := (ENNReal.rpow_le_rpow hmink (one_div_pos.mpr hq0).le).trans_eq
    (congrArg (· ^ (1 / q)) (lintegral_congr_ae hR))
  rw [← ENNReal.rpow_mul, one_div_div, show q / p * (1 / q) = 1 / p by field_simp] at hpow
  exact (lintegral_congr_ae hL ▸ rfl : eLpLqNorm P X p q T = _).trans_le hpow
/-- Continuous processes with `StronglyMeasurable` marginals are jointly `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_prod_of_continuous (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hm : ∀ t, StronglyMeasurable (X t)) (T : ℝ) : AEStronglyMeasurable
      (fun z : Ω × ℝ ↦ X z.2.toNNReal z.1) (P.prod (volume.restrict (Set.Ioo 0 T))) := by
  let ℱc : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 mΩ le_rfl
  have had : StronglyAdapted ℱc X := fun t ↦ hm t
  exact (((had.isStronglyPredictable_of_continuous hc).mono ℱc.predictable_le_prod).comp_measurable
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)).aestronglyMeasurable
/-- Real-valued Minkowski integral bound for `lpLqNorm` from a pointwise `L^p` majorant `B`. -/
theorem lpLqNorm_le_rpow_integral [SFinite P] {p q T : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hX : AEStronglyMeasurable (fun z : Ω × ℝ ↦ X z.2.toNNReal z.1)
      (P.prod (volume.restrict (Set.Ioo 0 T)))) {B : ℝ → ℝ} (hB_nn : ∀ u ∈ Set.Ioo 0 T, 0 ≤ B u)
    (hB_int : IntegrableOn (fun u ↦ B u ^ q) (Set.Ioo 0 T) volume)
    (hbound : ∀ u ∈ Set.Ioo 0 T,
      eLpNorm (X u.toNNReal) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (B u)) :
    eLpLqNorm P X p q T < ⊤ ∧ lpLqNorm P X p q T ≤ (∫ u in Set.Ioo 0 T, B u ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hmono : ∫⁻ u in Set.Ioo 0 T, eLpNorm (X u.toNNReal) (ENNReal.ofReal p) P ^ q ≤
      ENNReal.ofReal (∫ u in Set.Ioo 0 T, B u ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hB_int
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ Real.rpow_nonneg (hB_nn u hu) q)]
    exact setLIntegral_mono' measurableSet_Ioo fun u hu ↦ (ENNReal.rpow_le_rpow (hbound u hu)
      hq0.le).trans_eq (ENNReal.ofReal_rpow_of_nonneg (hB_nn u hu) hq0.le)
  have he : eLpLqNorm P X p q T ≤ ENNReal.ofReal ((∫ u in Set.Ioo 0 T, B u ^ q) ^ (1 / q)) :=
    (eLpLqNorm_le_lintegral_eLpNorm hq hqp hX).trans <| (ENNReal.rpow_le_rpow hmono
      (one_div_pos.mpr hq0).le).trans_eq <| ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg
        measurableSet_Ioo fun u hu ↦ Real.rpow_nonneg (hB_nn u hu) q) (one_div_pos.mpr hq0).le
  exact ⟨he.trans_lt ENNReal.ofReal_lt_top, (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo
      fun u hu ↦ Real.rpow_nonneg (hB_nn u hu) q) _))⟩
end ProcessNorms

section QuantitativeKolmogorovChentsov

/-- Explicit positive constant in the quantitative Kolmogorov–Chentsov `C^β(L^p) → L^p(C^ν)`
embedding on `[0, T]`. -/
def kcHolderConst (p β ν T : ℝ) : ℝ :=
  max 1 (((2 : ℝ) ^ ν + 1) / (1 - (2 : ℝ) ^ (-ν)) * (1 + T ^ (-ν)) *
    T ^ β / (1 - (2 : ℝ) ^ (-(β - 1 / p - ν))))
/-- Definitional formula for `kcHolderConst`. -/
theorem kcHolderConst_def (p β ν T : ℝ) :
    kcHolderConst p β ν T = max 1 (((2 : ℝ) ^ ν + 1) / (1 - (2 : ℝ) ^ (-ν)) * (1 + T ^ (-ν)) *
      T ^ β / (1 - (2 : ℝ) ^ (-(β - 1 / p - ν)))) := rfl
/-- `kcHolderConst p β ν T` is strictly positive (in fact `≥ 1`). -/
theorem kcHolderConst_pos (p β ν T : ℝ) : 0 < kcHolderConst p β ν T :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- **Quantitative Kolmogorov–Chentsov Embedding (`C^β([0, T]; L^p(Ω)) ↪ L^p(Ω; C^ν([0, T]))`)**:
for any continuous process `Y` with `AEStronglyMeasurable` marginals and finite `eHolderLpNorm`
(`1 ≤ p`, `0 < T`, `0 < ν < β - 1 / p`), sample paths are almost surely `ν`-Hölder on `[0, T]`,
`eLpHolderNorm P Y p ν T < ⊤`, and
`lpHolderNorm P Y p ν T ≤ kcHolderConst p β ν T * holderLpNorm P Y p β T`. -/
theorem lpHolderNorm_le_kcHolderConst_mul {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {p β ν T : ℝ} (hp : 1 ≤ p) (hT : 0 < T) (hν : ν ∈ Set.Ioo 0 (β - 1 / p)) {Y : ℝ≥0 → Ω → E}
    (hYc : ∀ ω, Continuous (fun t ↦ Y t ω)) (hYm : ∀ t, AEStronglyMeasurable (Y t) P)
    (hYf : eHolderLpNorm P Y p β T < ⊤) :
    (∀ᵐ ω ∂P, MemHolder ν.toNNReal (fun t : Set.Icc (0 : ℝ≥0) T.toNNReal ↦ Y t.1 ω)) ∧
      eLpHolderNorm P Y p ν T < ⊤ ∧
      lpHolderNorm P Y p ν T ≤ kcHolderConst p β ν T * holderLpNorm P Y p β T := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hT_nn : (0 : ℝ≥0) < T.toNNReal := Real.toNNReal_pos.mpr hT
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  have hc0_fin : eC0LpNorm P Y p T < ⊤ := le_self_add.trans_lt hYf
  have hsem_fin : eHolderLpSeminorm P Y p β T < ⊤ := le_add_self.trans_lt hYf
  let A₀ : ℝ := c0LpNorm P Y p T; let A₁ : ℝ := holderLpSeminorm P Y p β T
  have hA₀ : 0 ≤ A₀ := ENNReal.toReal_nonneg; have hA₁ : 0 ≤ A₁ := ENNReal.toReal_nonneg
  let U : ℝ≥0 → Ω → E := fun u ω ↦ Y (T.toNNReal * u) ω
  let D : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ⨆ k : Fin (2 ^ n), ‖U (((k.1 + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - U ((k.1 : ℝ≥0) / 2 ^ n) ω‖ₑ
  have hD_aem (n : ℕ) : AEMeasurable (D n) P :=
    AEMeasurable.iSup fun k ↦ ((hYm _).sub (hYm _)).eNorm
  have hD_lp (n : ℕ) : (∫⁻ ω, D n ω ^ p ∂P) ^ (1 / p) ≤
      ENNReal.ofReal (A₁ * T ^ β * (2 : ℝ) ^ (-(β - 1 / p) * (n : ℝ))) := by
    have hpt_le (ω : Ω) : D n ω ^ p ≤ ∑ k : Fin (2 ^ n),
        ‖U (((k.1 + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - U ((k.1 : ℝ≥0) / 2 ^ n) ω‖ₑ ^ p := by
      let g : Fin (2 ^ n) → ℝ≥0∞ :=
        fun k ↦ ‖U (((k.1 + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - U ((k.1 : ℝ≥0) / 2 ^ n) ω‖ₑ
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ g
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos zero_lt_two n⟩⟩)
      dsimp only [D]; rw [show ⨆ k, g k = g k₀ from
        le_antisymm (iSup_le fun k ↦ hk₀ k (Finset.mem_univ k)) (le_iSup g k₀)]
      exact Finset.single_le_sum (f := fun k ↦ g k ^ p) (fun _ _ ↦ zero_le) (Finset.mem_univ k₀)
    have hstep (k : Fin (2 ^ n)) :
        ∫⁻ ω, ‖U (((k.1 + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - U ((k.1 : ℝ≥0) / 2 ^ n) ω‖ₑ ^ p ∂P ≤
          ENNReal.ofReal (A₁ * T ^ β * (2 : ℝ) ^ (-β * (n : ℝ))) ^ p := by
      let u : ℝ≥0 := (k.1 : ℝ≥0) / 2 ^ n; let v : ℝ≥0 := ((k.1 + 1 : ℕ) : ℝ≥0) / 2 ^ n
      have huv : u < v := by dsimp [u, v]; gcongr; exact_mod_cast Nat.lt_succ_self k.1
      have hv1 : v ≤ 1 := (div_le_one₀ (by positivity)).mpr (by exact_mod_cast k.2)
      have hdiff : ((T.toNNReal * v : ℝ≥0) : ℝ) - ((T.toNNReal * u : ℝ≥0) : ℝ) =
          T * (2 : ℝ) ^ (-(n : ℝ)) := by
        simp only [NNReal.coe_mul, hT_coe, u, v, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
          NNReal.coe_ofNat, Real.rpow_neg zero_le_two, Real.rpow_natCast]; push_cast; ring
      have hel := eLpNorm_sub_le_eHolderLpSeminorm_mul (P := P) (X := Y) (p := p) (β := β)
        (mul_lt_mul_of_pos_left huv hT_nn)
        (by simpa using mul_le_mul_of_nonneg_left hv1 (zero_le : (0 : ℝ≥0) ≤ T.toNNReal))
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top ((hYm _).sub (hYm _)),
        ENNReal.toReal_ofReal hp0.le, hdiff, Real.mul_rpow hT.le (Real.rpow_nonneg zero_le_two _),
        ← Real.rpow_mul zero_le_two, show -(n : ℝ) * β = -β * (n : ℝ) by ring,
        ← ENNReal.ofReal_toReal hsem_fin.ne, ← holderLpSeminorm_def, ← ENNReal.ofReal_mul hA₁,
        ← mul_assoc] at hel
      have hpow := ENNReal.rpow_le_rpow hel hp0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
    have hsum_le : ∫⁻ ω, D n ω ^ p ∂P ≤
        ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (A₁ * T ^ β * (2 : ℝ) ^ (-β * (n : ℝ))) ^ p :=
      (lintegral_mono hpt_le).trans <|
        (lintegral_finsetSum' _ fun _ _ ↦ (((hYm _).sub (hYm _)).eNorm).pow_const p).trans_le <|
          (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq (by simp)
    have hrp := ENNReal.rpow_le_rpow hsum_le (one_div_pos.mpr hp0).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hrp
    have h2 : (((2 ^ n : ℕ) : ℝ≥0∞) ^ (1 / p)) = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) := by
      rw [← ENNReal.ofReal_natCast (2 ^ n), Nat.cast_pow, Nat.cast_ofNat,
        ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two, mul_one_div]
    refine hrp.trans_eq ?_; rw [h2, ← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [show (2 : ℝ) ^ ((n : ℝ) / p) * (A₁ * T ^ β * (2 : ℝ) ^ (-β * (n : ℝ))) =
        A₁ * T ^ β * ((2 : ℝ) ^ ((n : ℝ) / p) * (2 : ℝ) ^ (-β * (n : ℝ))) by ring,
      ← Real.rpow_add two_pos]; congr 2; ring
  let C : Ω → ℝ≥0∞ := fun ω ↦ ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (ν * (n : ℝ))) * D n ω
  let δ : ℝ := β - 1 / p - ν; have hδ : 0 < δ := sub_pos.mpr hν.2; let r : ℝ := (2 : ℝ) ^ (-δ)
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hC_aem : AEMeasurable C P := AEMeasurable.tsum fun n ↦ (hD_aem n).const_mul _
  have hC_lp : (∫⁻ ω, C ω ^ p ∂P) ^ (1 / p) ≤ ENNReal.ofReal (A₁ * T ^ β / (1 - r)) := by
    let f : Ω → ℕ → ℝ≥0∞ := fun ω n ↦ ENNReal.ofReal ((2 : ℝ) ^ (ν * (n : ℝ))) * D n ω
    have hf_aem : AEMeasurable (Function.uncurry f) (P.prod Measure.count) := by
      rw [show Function.uncurry f = fun z : Ω × ℕ ↦
          ∑' n : ℕ, ({n} : Set ℕ).indicator (fun _ ↦ f z.1 n) z.2 by
        ext ⟨ω, m⟩; rw [tsum_eq_single m (fun n hnm ↦ by simp [hnm.symm])]; simp]
      refine AEMeasurable.tsum fun n ↦ ?_
      have hm1 : AEMeasurable (fun z : Ω × ℕ ↦ f z.1 n) (P.prod Measure.count) :=
        ((hD_aem n).const_mul _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      exact (hm1.indicator (MeasurableSet.univ.prod (measurableSet_singleton n))).congr
        (.of_forall fun ⟨_, m⟩ ↦ by by_cases hmn : m = n <;> simp [hmn])
    have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := P) (ν := Measure.count) hf_aem hp
    simp_rw [lintegral_count] at hmink
    have hterm (n : ℕ) : (∫⁻ ω, f ω n ^ p ∂P) ^ (1 / p) ≤ ENNReal.ofReal (A₁ * T ^ β * r ^ n) := by
      simp_rw [f, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [lintegral_const_mul'' _ ((hD_aem n).pow_const p),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      refine (mul_le_mul_of_nonneg_left (hD_lp n) zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]; congr 1
      rw [show (2 : ℝ) ^ (ν * (n : ℝ)) * (A₁ * T ^ β * (2 : ℝ) ^ (-(β - 1 / p) * (n : ℝ))) =
          A₁ * T ^ β * ((2 : ℝ) ^ (ν * (n : ℝ)) * (2 : ℝ) ^ (-(β - 1 / p) * (n : ℝ))) by ring,
        ← Real.rpow_add two_pos, ← Real.rpow_natCast r n, ← Real.rpow_mul zero_le_two]
      congr 2; dsimp [δ]; ring
    exact hmink.trans <| (tsum_le_tsum hterm).trans_eq <| (ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ by positivity) ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left _)).symm.trans <|
        by rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, div_eq_mul_inv]
  have hC_ae_fin : ∀ᵐ ω ∂P, C ω < ⊤ := by
    have hCp_lt : ∫⁻ ω, C ω ^ p ∂P < ⊤ := by
      by_contra htop; rw [not_lt_top_iff] at htop; have := hC_lp.trans_lt ENNReal.ofReal_lt_top
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at this; exact lt_irrefl _ this
    filter_upwards [ae_lt_top' (hC_aem.pow_const p) hCp_lt.ne] with ω hω
    by_contra htop; rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp0] at hω; exact lt_irrefl _ hω
  let Lν : ℝ := ((2 : ℝ) ^ ν + 1) / (1 - (2 : ℝ) ^ (-ν))
  have hLν_pos : 0 < Lν := div_pos (by positivity)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hν.1)))
  let K₁ : ℝ := Lν * (1 + T ^ (-ν)); have hK₁_pos : 0 < K₁ := mul_pos hLν_pos (by positivity)
  have hpath : ∀ᵐ ω ∂P, MemHolder ν.toNNReal (fun t : Set.Icc (0 : ℝ≥0) T.toNNReal ↦ Y t.1 ω) ∧
      ePathHolderNorm Y ν T ω ≤ ‖Y 0 ω‖ₑ + ENNReal.ofReal K₁ * C ω := by
    filter_upwards [hC_ae_fin] with ω hCω
    let c : ℝ := (C ω).toReal; have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg
    have hU_inc (n k : ℕ) (hk : k < 1 * 2 ^ n) : dist (U ((k : ℝ≥0) / 2 ^ n) ω)
        (U (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω) ≤ c * (2 : ℝ) ^ (-ν * (n : ℝ)) := by
      have hle_C : ENNReal.ofReal ((2 : ℝ) ^ (ν * (n : ℝ))) *
          ‖U (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - U ((k : ℝ≥0) / 2 ^ n) ω‖ₑ ≤ C ω :=
        (mul_le_mul_of_nonneg_left (le_iSup (fun j : Fin (2 ^ n) ↦
          ‖U (((j.1 + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - U ((j.1 : ℝ≥0) / 2 ^ n) ω‖ₑ)
            ⟨k, by simpa using hk⟩) zero_le).trans
          (le_tsum (fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (ν * (m : ℝ))) * D m ω) n)
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_toReal hCω.ne] at hle_C; rw [dist_comm, dist_eq_norm]
      refine (?_ : _ = ((2 : ℝ) ^ (ν * (n : ℝ)) * _) * (2 : ℝ) ^ (-ν * (n : ℝ))).trans_le
        (mul_le_mul_of_nonneg_right ((ENNReal.ofReal_le_ofReal_iff hc_nn).mp hle_C)
          (Real.rpow_nonneg zero_le_two _))
      rw [mul_assoc, mul_comm ‖_‖, ← mul_assoc, ← Real.rpow_add two_pos,
        show ν * (n : ℝ) + -ν * (n : ℝ) = 0 by ring, Real.rpow_zero, one_mul]
    have hU_cont : Continuous (fun u ↦ U u ω) := (hYc ω).comp (continuous_const.mul continuous_id)
    obtain ⟨-, -, hglob⟩ := ProbabilityTheory.dist_le_of_tendsto_dyadicFloorTime
      (f := fun u ↦ U u ω) (g := fun u ↦ U u ω) (K := 1) hc_nn hν.1 hU_inc
      fun u _ ↦ hU_cont.continuousAt.tendsto.comp (tendsto_dyadicFloorTime u)
    have hchain {u v : ℝ≥0} (hu : u ≤ 1) (hv : v ≤ 1) :
        dist (U u ω) (U v ω) ≤ Lν * c * dist u v ^ ν := by
      simpa only [Nat.cast_one, Real.one_rpow, one_mul] using
        hglob le_rfl ⟨zero_le, by simpa using hu⟩ ⟨zero_le, by simpa using hv⟩
    have hY_lip {s t : ℝ≥0} (hs : s ≤ T.toNNReal) (ht : t ≤ T.toNNReal) :
        dist (Y s ω) (Y t ω) ≤ Lν * T ^ (-ν) * c * dist s t ^ ν := by
      have h1 := hchain ((div_le_one₀ hT_nn).mpr hs) ((div_le_one₀ hT_nn).mpr ht)
      have hduv : dist (s / T.toNNReal) (t / T.toNNReal) = dist s t / T := by
        simp only [NNReal.dist_eq, NNReal.coe_div, hT_coe, ← sub_div, abs_div, abs_of_pos hT]
      dsimp only [U] at h1; rw [mul_div_cancel₀ _ hT_nn.ne', mul_div_cancel₀ _ hT_nn.ne', hduv,
        Real.div_rpow dist_nonneg hT.le, div_eq_mul_inv, ← Real.rpow_neg hT.le] at h1
      exact h1.trans_eq (by ring)
    have hHW : HolderWith (NNReal.mk (Lν * T ^ (-ν) * c) (by positivity)) ν.toNNReal
        (fun t : Set.Icc (0 : ℝ≥0) T.toNNReal ↦ Y t.1 ω) := fun x y ↦ by
      rw [edist_dist, edist_dist, Real.coe_toNNReal ν hν.1.le,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg hν.1.le, ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_mk, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hY_lip x.2.2 y.2.2)
    have hsup_le : (⨆ t ∈ Set.Icc (0 : ℝ≥0) T.toNNReal, ‖Y t ω‖ₑ) ≤
        ‖Y 0 ω‖ₑ + ENNReal.ofReal (Lν * c) := iSup₂_le fun t ht ↦ by
      have h1 := hchain zero_le ((div_le_one₀ hT_nn).mpr ht.2)
      have hd1 : dist (0 : ℝ≥0) (t / T.toNNReal) ≤ 1 := by
        rw [NNReal.dist_eq, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg NNReal.zero_le_coe]
        exact_mod_cast (div_le_one₀ hT_nn).mpr ht.2
      simp only [U, mul_zero] at h1; rw [mul_div_cancel₀ _ hT_nn.ne'] at h1
      have h0t := h1.trans (mul_le_of_le_one_right (by positivity)
        ((Real.rpow_le_rpow dist_nonneg hd1 hν.1.le).trans_eq (Real.one_rpow ν)))
      have htri : ‖Y t ω‖ ≤ ‖Y 0 ω‖ + Lν * c := by
        have := norm_sub_norm_le (Y t ω) (Y 0 ω); rw [← dist_eq_norm, dist_comm] at this; linarith
      rw [← ofReal_norm, ← ofReal_norm (Y 0 ω),
        ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]; exact ENNReal.ofReal_le_ofReal htri
    refine ⟨hHW.memHolder, ?_⟩
    have heh := hHW.eHolderNorm_le.trans_eq (by rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mk])
    rw [ePathHolderNorm_def]; refine (add_le_add hsup_le heh).trans_eq ?_
    rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show Lν * c + Lν * T ^ (-ν) * c = K₁ * c by dsimp [K₁]; ring,
      ENNReal.ofReal_mul hK₁_pos.le, ENNReal.ofReal_toReal hCω.ne]
  have hY0_lp : (∫⁻ ω, ‖Y 0 ω‖ₑ ^ p ∂P) ^ (1 / p) ≤ ENNReal.ofReal A₀ := by
    rw [← ENNReal.toReal_ofReal hp0.le,
      ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top (hYm 0),
      show A₀ = (eC0LpNorm P Y p T).toReal from rfl, ENNReal.ofReal_toReal hc0_fin.ne]
    exact eLpNorm_le_eC0LpNorm zero_le
  have hKC_lp : (∫⁻ ω, (ENNReal.ofReal K₁ * C ω) ^ p ∂P) ^ (1 / p) ≤
      ENNReal.ofReal (K₁ * T ^ β / (1 - r) * A₁) := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul'' _ (hC_aem.pow_const p),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    exact (mul_le_mul_of_nonneg_left hC_lp zero_le).trans_eq
      (by rw [← ENNReal.ofReal_mul hK₁_pos.le]; congr 1; ring)
  have hsum_lp : eLpHolderNorm P Y p ν T ≤
      ENNReal.ofReal (kcHolderConst p β ν T * holderLpNorm P Y p β T) := by
    have hmono := lintegral_mono_ae (hpath.mono fun _ hω ↦ ENNReal.rpow_le_rpow hω.2 hp0.le)
    have htri := ENNReal.lintegral_Lp_add_le (hYm 0).eNorm (hC_aem.const_mul (ENNReal.ofReal K₁)) hp
    simp only [Pi.add_apply] at htri; refine (ENNReal.rpow_le_rpow hmono (one_div_pos.mpr hp0).le
      ).trans <| htri.trans <| ((add_le_add hY0_lp hKC_lp).trans_eq (ENNReal.ofReal_add hA₀
        (mul_nonneg (div_nonneg (mul_nonneg hK₁_pos.le (Real.rpow_nonneg hT.le β))
          (sub_pos.mpr hr_lt).le) hA₁)).symm).trans <| ENNReal.ofReal_le_ofReal ?_
    have hc1 : 1 ≤ kcHolderConst p β ν T := le_max_left _ _
    have hc2 : K₁ * T ^ β / (1 - r) ≤ kcHolderConst p β ν T := le_max_right _ _
    dsimp only [holderLpNorm, A₀, A₁]; nlinarith
  exact ⟨hpath.mono fun _ h ↦ h.1, hsum_lp.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_lp).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (kcHolderConst_pos p β ν T).le (add_nonneg hA₀ hA₁)))⟩
private lemma exists_countable_cofinal_horizons (S : Set ℝ) :
    ∃ u : ℕ → ℝ, (S.Nonempty → ∀ n, u n ∈ S) ∧ ∀ x ∈ S, ∃ n, x ≤ u n := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ 0, fun h ↦ (Set.not_nonempty_empty h).elim, fun _ hx ↦ hx.elim⟩
  by_cases hbdd : BddAbove S
  · by_cases hmem : sSup S ∈ S
    · exact ⟨fun _ ↦ sSup S, fun _ _ ↦ hmem, fun x hx ↦ ⟨0, le_csSup hbdd hx⟩⟩
    · choose u hu_mem hu_gt using fun n : ℕ ↦
        exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) (by positivity : (0 : ℝ) < 1 / (n + 1)))
      refine ⟨u, fun _ ↦ hu_mem, fun x hx ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        (sub_pos.mpr (lt_of_le_of_ne (le_csSup hbdd hx) fun heq ↦ hmem (heq ▸ hx)))
      exact ⟨n, by linarith [hu_gt n]⟩
  · choose u hu_mem hu_gt using fun n : ℕ ↦ not_bddAbove_iff.mp hbdd n
    exact ⟨u, fun _ ↦ hu_mem, fun x _ ↦ let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, hn.trans (hu_gt n).le⟩⟩
/-- **Global Continuous and Locally `ν`-Hölder Modification Theorem**: if an `ℱ`-adapted process
`Z` into a complete second-countable Borel normed space has finite `eHolderLpNorm P Z p (α T) T`
with `1 ≤ p` and `α T ∈ (1 / p, 1]` on every horizon `T > 0`, and `ℱ 0` contains all `P`-null sets,
then `Z` admits a global `ℱ`-adapted modification `X` whose sample paths are continuous on `ℝ≥0`
and `ν`-Hölder on `[0, T]` for **every** `ω : Ω`, `T > 0`, and `ν ∈ (0, α T - 1 / p)`. -/
theorem exists_adapted_continuous_modification_of_eHolderLpNorm_lt_top
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (hnull : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s) {p : ℝ} (hp : 1 ≤ p)
    {α : ℝ → ℝ} (hα : ∀ T : ℝ, 0 < T → α T ∈ Set.Ioc (1 / p) 1)
    {Z : ℝ≥0 → Ω → E} (hZa : Adapted ℱ Z)
    (hZ_fin : ∀ T : ℝ, 0 < T → eHolderLpNorm P Z p (α T) T < ⊤) :
    ∃ X : ℝ≥0 → Ω → E, Adapted ℱ X ∧ (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      (∀ t : ℝ≥0, X t =ᵐ[P] Z t) ∧ ∀ (T : ℝ), 0 < T →
        eHolderLpNorm P X p (α T) T = eHolderLpNorm P Z p (α T) T ∧
        ∀ ν ∈ Set.Ioo 0 (α T - 1 / p),
          (∀ ω, MemHolder ν.toNNReal (fun t : Set.Icc (0 : ℝ≥0) T.toNNReal ↦ X t.1 ω)) ∧
            eLpHolderNorm P X p ν T < ⊤ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hZm (t : ℝ≥0) : Measurable (Z t) := (hZa t).mono (ℱ.le t) le_rfl
  have hkol_stop (m : ℕ) : ∃ Ym : ℝ≥0 → Ω → E,
      IsModification P Ym (fun t ω ↦ Z (min t (m + 1 : ℝ≥0)) ω) ∧
        ∀ᵐ ω ∂P, Continuous (fun t ↦ Ym t ω) := by
    let N : ℝ := (m : ℝ) + 1; have hN : 0 < N := by positivity
    have hN_nn : N.toNNReal = (m + 1 : ℝ≥0) := by
      dsimp [N]; rw [Real.toNNReal_add (Nat.cast_nonneg m) zero_le_one]; simp
    have hsem : eHolderLpSeminorm P Z p (α N) N < ⊤ := le_add_self.trans_lt (hZ_fin N hN)
    let S : ℝ := (eHolderLpSeminorm P Z p (α N) N).toReal
    have hq1 : 1 < p * α N := by have h := (div_lt_iff₀ hp0).mp (hα N hN).1; linarith
    have hkp : IsKolmogorovProcess (fun t ω ↦ Z (min t (m + 1 : ℝ≥0)) ω) P p (p * α N)
        (S ^ p).toNNReal := by
      refine ⟨fun s t ↦ BorelSpace.measurable_eq (α := E × E) ▸ (hZm _).prodMk (hZm _),
        fun s t ↦ ?_, hp0, zero_lt_one.trans hq1⟩
      have hord {a b : ℝ≥0} (hab : a < b) (hb : b ≤ N.toNNReal) : ∫⁻ ω, edist (Z a ω) (Z b ω) ^ p
          ∂P ≤ ((S ^ p).toNNReal : ℝ≥0∞) * edist a b ^ (p * α N) := by
        have hel := eLpNorm_sub_le_eHolderLpSeminorm_mul (P := P) (X := Z) (p := p) (β := α N)
          hab hb
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
          ((hZm b).stronglyMeasurable.sub (hZm a).stronglyMeasurable).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le, ← ENNReal.ofReal_toReal hsem.ne] at hel
        have hpow := ENNReal.rpow_le_rpow hel hp0.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at hpow
        have hdist : ENNReal.ofReal (((b : ℝ) - (a : ℝ)) ^ α N) ^ p = edist a b ^ (p * α N) := by
          rw [edist_dist, NNReal.dist_eq, abs_of_neg (sub_neg.mpr (by exact_mod_cast hab)), neg_sub,
            ← ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab.le))
              (le_trans (by positivity : 0 ≤ 1 / p) (hα N hN).1.le), ← ENNReal.rpow_mul, mul_comm]
        have hS : ENNReal.ofReal S ^ p = ((S ^ p).toNNReal : ℝ≥0∞) :=
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le
        simp_rw [edist_comm (Z a _), eDist_eq_eNorm_sub]; exact hpow.trans_eq (by rw [hS, hdist])
      have hmin_ed : edist (min s (m + 1 : ℝ≥0)) (min t (m + 1 : ℝ≥0)) ≤ edist s t := by
        have hlip := (LipschitzWith.id.min_const (m + 1 : ℝ≥0)).dist_le_mul s t
        rw [NNReal.coe_one, one_mul] at hlip; rw [edist_dist, edist_dist]
        exact ENNReal.ofReal_le_ofReal hlip
      rcases lt_trichotomy (min s (m + 1 : ℝ≥0)) (min t (m + 1 : ℝ≥0)) with hlt | heq | hgt
      · exact (hord hlt (hN_nn ▸ min_le_right t _)).trans (mul_le_mul_of_nonneg_left
          (ENNReal.rpow_le_rpow hmin_ed (zero_lt_one.trans hq1).le) zero_le)
      · simp [heq, ENNReal.zero_rpow_of_pos hp0]
      · rw [edist_comm (min s _) (min t _)] at hmin_ed; simp_rw [edist_comm (Z (min s _) _)]
        exact (hord hgt (hN_nn ▸ min_le_right s _)).trans (mul_le_mul_of_nonneg_left
          (ENNReal.rpow_le_rpow hmin_ed (zero_lt_one.trans hq1).le) zero_le)
    obtain ⟨Ym, hmod, hpaths⟩ := hkp.IsAEKolmogorovProcess.exists_ae_holderOnWith_isModification hq1
    exact ⟨Ym, hmod, hpaths.mono fun _ h ↦ h.1⟩
  choose Ym hYm_mod hYm_cont using hkol_stop
  let Y₀ (t : ℝ≥0) (ω : Ω) : E := limUnder atTop (fun n ↦ Z (dyadicFloorTime n t) ω)
  have hY₀_sa : StronglyAdapted ℱ Y₀ := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t; exact StronglyMeasurable.limUnder fun n ↦
      (hZa (dyadicFloorTime n t)).stronglyMeasurable.mono (ℱ.mono (dyadicFloorTime_le n t))
  have hae_eq_Ym : ∀ᵐ ω ∂P, ∀ m : ℕ, Continuous (fun t ↦ Ym m t ω) ∧
      ∀ t : ℝ≥0, t ≤ (m + 1 : ℝ≥0) → Y₀ t ω = Ym m t ω := by
    have hdyad := ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k : ℕ ↦
      (isModification_iff.mp (hYm_mod m)) ((k : ℝ≥0) / 2 ^ n)
    filter_upwards [ae_all_iff.mpr hYm_cont, hdyad] with ω hc hd m
    refine ⟨hc m, fun t ht ↦ Tendsto.limUnder_eq (((hc m).continuousAt.tendsto.comp
      (tendsto_dyadicFloorTime t)).congr fun n ↦ ?_)⟩
    dsimp only [Function.comp_apply]; rw [dyadicFloorTime_def, hd m n ⌊t * 2 ^ n⌋₊,
      min_eq_left (dyadicFloorTime_def n t ▸ (dyadicFloorTime_le n t).trans ht)]
  have hY₀_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y₀ t ω) := hae_eq_Ym.mono fun ω hω ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hω ⌊t⌋₊).1.continuousAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds (by exact_mod_cast Nat.lt_floor_add_one t))
        fun s hs ↦ (hω ⌊t⌋₊).2 s hs.le)
  have hY₀_mod (t : ℝ≥0) : Y₀ t =ᵐ[P] Z t := by
    have htm : t ≤ (⌊t⌋₊ + 1 : ℝ≥0) := by exact_mod_cast (Nat.lt_floor_add_one t).le
    filter_upwards [hae_eq_Ym, (isModification_iff.mp (hYm_mod ⌊t⌋₊)) t] with ω hω hmod
    rw [(hω ⌊t⌋₊).2 t htm, hmod, min_eq_left htm]
  let B₀ : Set Ω := {ω | ¬ Continuous (fun t ↦ Y₀ t ω)}
  let X₁ (t : ℝ≥0) (ω : Ω) : E := if ω ∈ B₀ then 0 else Y₀ t ω
  have hX₁_cont (ω : Ω) : Continuous (fun t ↦ X₁ t ω) := by
    by_cases hω : ω ∈ B₀; · simp [X₁, hω, continuous_const]
    · simp only [X₁, hω, ↓reduceIte]; exact not_not.mp hω
  have hX₁_sa : StronglyAdapted ℱ X₁ := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t; exact StronglyMeasurable.ite
      (ℱ.mono zero_le _ (hnull B₀ (ae_iff.mp hY₀_cont))) stronglyMeasurable_const (hY₀_sa t)
  have hX₁_mod (t : ℝ≥0) : X₁ t =ᵐ[P] Z t := by
    filter_upwards [compl_mem_ae_iff.mpr (ae_iff.mp hY₀_cont), hY₀_mod t] with ω hω hmod
    simp [X₁, show ω ∉ B₀ from hω, hmod]
  let S_rat (q : ℚ) : Set ℝ := {T : ℝ | 0 < T ∧ (q : ℝ) < α T - 1 / p}
  choose u_rat hu_mem hu_ge using fun q : ℚ ↦ exists_countable_cofinal_horizons (S_rat q)
  let E_bad (q : ℚ) (n : ℕ) : Set Ω := if 0 < (q : ℝ) ∧ (S_rat q).Nonempty then
    {ω | ¬ MemHolder (q : ℝ).toNNReal
      (fun t : Set.Icc (0 : ℝ≥0) (u_rat q n).toNNReal ↦ X₁ t.1 ω)} else ∅
  have hPB₁ : P (⋃ (q : ℚ) (n : ℕ), E_bad q n) = 0 :=
    measure_iUnion_null fun q ↦ measure_iUnion_null fun n ↦ by
      dsimp [E_bad]; split_ifs with h
      · obtain ⟨hu_pos, hu_lt⟩ := hu_mem q h.2 n
        exact ae_iff.mp (lpHolderNorm_le_kcHolderConst_mul hp hu_pos ⟨h.1, hu_lt⟩ hX₁_cont
          (fun t ↦ ((hX₁_sa t).mono (ℱ.le t)).aestronglyMeasurable)
          ((eHolderLpNorm_congr_ae hX₁_mod p _ _).2.1.trans_lt (hZ_fin _ hu_pos))).1
      · exact measure_empty
  let B₁ : Set Ω := ⋃ (q : ℚ) (n : ℕ), E_bad q n
  let X (t : ℝ≥0) (ω : Ω) : E := if ω ∈ B₁ then 0 else X₁ t ω
  have hX_cont (ω : Ω) : Continuous (fun t ↦ X t ω) := by
    by_cases hω : ω ∈ B₁ <;> simp [X, hω, continuous_const, hX₁_cont ω]
  have hX_sa : StronglyAdapted ℱ X := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t; exact StronglyMeasurable.ite
      (ℱ.mono zero_le _ (hnull B₁ hPB₁)) stronglyMeasurable_const (hX₁_sa t)
  have hX_mod (t : ℝ≥0) : X t =ᵐ[P] Z t := by
    filter_upwards [compl_mem_ae_iff.mpr hPB₁, hX₁_mod t] with ω hω hmod
    simp [X, show ω ∉ B₁ from hω, hmod]
  refine ⟨X, fun t ↦ (hX_sa t).measurable, hX_cont, hX_mod, fun T hT ↦ ?_⟩
  have hnorm_eq := (eHolderLpNorm_congr_ae hX_mod p (α T) T).2.1
  refine ⟨hnorm_eq, fun ν hν ↦ ⟨fun ω ↦ ?_, (lpHolderNorm_le_kcHolderConst_mul hp hT hν hX_cont
    (fun t ↦ ((hX_sa t).mono (ℱ.le t)).aestronglyMeasurable)
    (hnorm_eq.trans_lt (hZ_fin T hT))).2.1⟩⟩
  by_cases hω : ω ∈ B₁; · simp [X, hω]
  obtain ⟨q, hνq, hqα⟩ := exists_rat_btwn hν.2
  have hT_mem : T ∈ S_rat q := ⟨hT, hqα⟩; obtain ⟨n, hn⟩ := hu_ge q T hT_mem
  have hnot_bad : ω ∉ E_bad q n := fun hb ↦ hω (Set.mem_iUnion₂.mpr ⟨q, n, hb⟩)
  have hne_q : (S_rat q).Nonempty := ⟨T, hT_mem⟩
  simp only [E_bad, hν.1.trans hνq, hne_q, and_self, ↓reduceIte, Set.mem_ofPred,
    not_not] at hnot_bad
  obtain ⟨C, hC⟩ := hnot_bad; have hTU := Real.toNNReal_le_toNNReal hn
  have hres : MemHolder (q : ℝ).toNNReal (fun t : Set.Icc (0 : ℝ≥0) T.toNNReal ↦ X₁ t.1 ω) :=
    ⟨C, fun x y ↦ hC ⟨x.1, x.2.1, x.2.2.trans hTU⟩ ⟨y.1, y.2.1, y.2.2.trans hTU⟩⟩
  have _ : BoundedSpace (Set.Icc (0 : ℝ≥0) T.toNNReal) :=
    boundedSpace_val_set_iff.mpr (Metric.isBounded_Icc 0 T.toNNReal)
  simpa only [X, hω, ↓reduceIte] using hres.of_le (Real.toNNReal_le_toNNReal hνq.le)
end QuantitativeKolmogorovChentsov
end Papers.arxiv_2609_17472
end
