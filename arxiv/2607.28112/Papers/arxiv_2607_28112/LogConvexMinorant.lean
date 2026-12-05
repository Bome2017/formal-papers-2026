module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.AssociatedWeight

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Log-Convex Minorants, Hahn–Banach Duality, and Inclusion Characterization

Formalizes the log-convex minorant `\eqref{assoweightfctinv}` (`logConvexMinorant`), Hahn–Banach
duality `M^{lc} = M` for anisotropically log-convex weight sequences, `Lemma
\ref{inclusioncharacterizationlemma}`, and the Gevrey equivalence `\omega_{G^s} \sim id^{1/s}`.

## Main declarations

- `logConvexMinorant`, `isAnisoLogConvex_logConvexMinorant`, `anisoLogConvex_eq_logConvexMinorant`,
  `logConvex1D_eq_sSup`.
- `isWeightSeq_of_assocFunEReal_lt_top`, `isWeightSeq_of_assocFunEReal_le`,
  `isWeightSeq_of_seqLeGrowth`, `isWeightSeq_of_seqLittleO`,
  `inclusioncharacterization_le`, `inclusioncharacterization_littleO`,
  `inclusioncharacterization_le_of_logConvex`, `inclusioncharacterization_littleO_of_logConvex`,
  `seqLittleO1D_iff_assocFun1D_comp`, `weightFunEquiv_assocFun1D_gevreySeq`.

## Source correspondence & errata

- `Convolvedweights.tex`: Section 2.4 (`\label{assfctsection}`,
  `\eqref{assoweightfctinv}`, `Lemma \ref{inclusioncharacterizationlemma}`) and Section 4.3
  (`\eqref{Thm12igeneralequ2}`).
- Errata: None.
-/

public section
namespace Papers.arxiv_2607_28112
open Filter Finset Set MultiIndex Real
open scoped Topology

private lemma wpos {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M) (α : MultiIndex d) :
    0 < M α := isPosSeq_iff.mp (isWeightSeq_iff.mp hM).1 α

private lemma tendsto_const_inv_pow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa using Tendsto.rpow tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl hc.ne')

/-! ### Log-Convex Minorant and Hahn–Banach Duality -/

/-- Log-convex minorant `\eqref{assoweightfctinv}`:
$M^{\mathrm{lc}}_\alpha := M_0 \sup_{s > 0} s^\alpha \exp(-\omega_{\mathbf{M}}(s))$. -/
noncomputable def logConvexMinorant {d : ℕ} (M : MultiIndex d → ℝ) (α : MultiIndex d) : ℝ :=
  M 0 * sSup ((fun s : Fin d → ℝ ↦ monomial s α / exp (assocFun M s)) '' {s | ∀ i, 0 < s i})
theorem logConvexMinorant_def {d : ℕ} (M : MultiIndex d → ℝ) (α : MultiIndex d) :
    logConvexMinorant M α = M 0 * sSup ((fun s : Fin d → ℝ ↦
      monomial s α / exp (assocFun M s)) '' {s | ∀ i, 0 < s i}) := by rfl
private lemma minorant_props {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (α : MultiIndex d) :
    ((fun s : Fin d → ℝ ↦ monomial s α / exp (assocFun M s)) '' {s | ∀ i, 0 < s i}).Nonempty ∧
    M α / M 0 ∈ upperBounds ((fun s : Fin d → ℝ ↦ monomial s α / exp (assocFun M s)) ''
      {s | ∀ i, 0 < s i}) := by
  refine ⟨⟨_, 1, fun _ ↦ zero_lt_one, rfl⟩, ?_⟩; rintro _ ⟨s, hs, rfl⟩
  have hb := mul_abs_monomial_div_le_exp_assocFun hM s α
  rw [show |monomial s α| = monomial s α by
      rw [abs_monomial]; congr 1; ext i; exact abs_of_pos (hs i), div_le_iff₀ (wpos hM α)] at hb
  rw [div_le_div_iff₀ (exp_pos _) (wpos hM 0)]; linarith
/-- Upper bound $M^{\mathrm{lc}}_\alpha \le M_\alpha$ for every weight sequence $M$. -/
theorem logConvexMinorant_le {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (α : MultiIndex d) : logConvexMinorant M α ≤ M α := by
  rw [logConvexMinorant_def]
  exact (mul_le_mul_of_nonneg_left (csSup_le (minorant_props hM α).1 (minorant_props hM α).2)
    (wpos hM 0).le).trans_eq (mul_div_cancel₀ _ (wpos hM 0).ne')
/-- Strict positivity $0 < M^{\mathrm{lc}}_\alpha$ for every weight sequence $M$. -/
theorem logConvexMinorant_pos {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (α : MultiIndex d) : 0 < logConvexMinorant M α := by
  rw [logConvexMinorant_def]
  exact mul_pos (wpos hM 0) (lt_of_lt_of_le (div_pos (by rw [monomial_one_left]; norm_num)
    (exp_pos _)) (le_csSup ⟨_, (minorant_props hM α).2⟩ ⟨1, fun _ ↦ zero_lt_one, rfl⟩))
/-- Normalization at zero: $M^{\mathrm{lc}}_0 = M_0$ for every weight sequence $M$. -/
theorem logConvexMinorant_zero {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M) :
    logConvexMinorant M 0 = M 0 := by
  refine le_antisymm (logConvexMinorant_le hM 0) ?_
  obtain ⟨K, hK⟩ := exists_pow_le_of_isWeightSeq hM (by positivity : 0 ≤ 2 * max (M 0) 1)
  let Sf := (iicFinset (fun _ : Fin d ↦ max K 1)).erase 0
  let r₀ := if hne : Sf.Nonempty then Sf.inf' hne fun α ↦ (M α / M 0) ^ ((α.degree : ℝ)⁻¹) else 1
  let r := min (1 / 2 : ℝ) r₀
  have hr : 0 < r := lt_min (by norm_num) (by
    dsimp only [r₀]; split_ifs
    · rw [lt_inf'_iff]; exact fun _ _ ↦ rpow_pos_of_pos (div_pos (wpos hM _) (wpos hM 0)) _
    · exact zero_lt_one)
  have hz : assocFun M (fun _ ↦ r) = 0 := by
    refine le_antisymm ?_ (assocFun_nonneg M _)
    rw [← EReal.coe_le_coe_iff, coe_assocFun_eq_assocFunEReal hM, assocFunEReal_def]
    refine iSup_le fun α ↦ ?_; split_ifs with h0; · exact bot_le
    rw [EReal.coe_le_coe_iff]; by_cases hα : α = 0; · subst hα; simp [(wpos hM 0).ne']
    have hd : 1 ≤ α.degree := Nat.pos_of_ne_zero (mt eq_zero_of_degree_eq_zero hα)
    have hp : (0 : ℝ) < α.degree := Nat.cast_pos.mpr hd
    have hle : M 0 * r ^ α.degree ≤ M α := by
      by_cases hk : max K 1 ≤ α.degree
      · refine (mul_le_mul ((le_max_left (M 0) 1).trans (le_self_pow₀ (le_max_right (M 0) 1)
          (Nat.ne_of_gt hd))) (pow_le_pow_left₀ hr.le (min_le_left _ _) _) (by positivity)
          (by positivity)).trans ?_
        rw [← mul_pow]; exact (pow_le_pow_left₀ (by positivity)
          (by linarith [le_max_right (M 0) 1]) _).trans (hK α hk)
      · have hm : α ∈ Sf := mem_erase.mpr ⟨hα, mem_iicFinset_iff.mpr fun i ↦
          (apply_le_degree α i).trans (by omega)⟩
        have hrp := rpow_le_rpow hr.le ((min_le_right _ _).trans (by
          dsimp only [r₀]; split_ifs with h; exacts [inf'_le _ hm, absurd ⟨α, hm⟩ h])) hp.le
        rwa [← rpow_mul (div_pos (wpos hM α) (wpos hM 0)).le, inv_mul_cancel₀ hp.ne',
          rpow_one, rpow_natCast, le_div_iff₀ (wpos hM 0), mul_comm] at hrp
    rw [show |monomial (fun _ : Fin d ↦ r) α| = r ^ α.degree by
      rw [abs_monomial, monomial_def, degree_def, prod_pow_eq_pow_sum, abs_of_pos hr]]
    exact log_nonpos (div_nonneg (mul_nonneg (wpos hM 0).le (pow_nonneg hr.le _))
      (wpos hM α).le) ((div_le_one (wpos hM α)).mpr hle)
  rw [logConvexMinorant_def]
  have h1 : (1 : ℝ) ≤ sSup ((fun s : Fin d → ℝ ↦ monomial s 0 / exp (assocFun M s)) ''
      {s | ∀ i, 0 < s i}) := by
    rw [show (1 : ℝ) = monomial (fun _ : Fin d ↦ r) 0 / exp (assocFun M (fun _ ↦ r)) by simp [hz]]
    exact le_csSup ⟨_, (minorant_props hM 0).2⟩ ⟨fun _ ↦ r, fun _ ↦ hr, rfl⟩
  linarith [mul_le_mul_of_nonneg_left h1 (wpos hM 0).le]
/-- Anisotropic log-convexity of `logConvexMinorant M` for every weight sequence $M$. -/
theorem isAnisoLogConvex_logConvexMinorant {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M) :
    IsAnisoLogConvex (logConvexMinorant M) := by
  let Sx : (Fin d → ℝ) → Set ℝ := fun x ↦
    (fun s : Fin d → ℝ ↦ (∑ i : Fin d, x i * log (s i)) - assocFun M s) '' {s | ∀ i, 0 < s i}
  have hne : ∀ x, (Sx x).Nonempty := fun x ↦ ⟨_, 1, fun _ ↦ zero_lt_one, rfl⟩
  have hbdd : ∀ x, (∀ i, 0 ≤ x i) → BddAbove (Sx x) := fun x hx ↦ by
    refine ⟨(univ : Finset (Finset (Fin d))).sup' ⟨∅, mem_univ _⟩
      fun J ↦ log (M (fun i ↦ if i ∈ J then ⌈x i⌉₊ else 0) / M 0), ?_⟩
    rintro _ ⟨s, hs, rfl⟩; let J : Finset (Fin d) := univ.filter fun i ↦ 1 ≤ s i
    let αJ : MultiIndex d := fun i ↦ if i ∈ J then ⌈x i⌉₊ else 0
    have hsum : ∑ i : Fin d, x i * log (s i) ≤ log (monomial s αJ) := by
      rw [monomial_def, log_prod fun i _ ↦ (pow_pos (hs i) _).ne']
      refine sum_le_sum fun i _ ↦ ?_; rw [log_pow]; by_cases hi : 1 ≤ s i
      · have hm : i ∈ J := Finset.mem_filter.mpr ⟨mem_univ i, hi⟩
        simp only [αJ, hm, ↓reduceIte]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _)
          (log_nonneg hi)
      · push Not at hi; simp only [αJ, show i ∉ J by simp [J, not_le.mpr hi], ↓reduceIte,
          Nat.cast_zero, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hx i) (log_nonpos (hs i).le hi.le)
    have hmp : 0 < monomial s αJ := by
      rw [monomial_def]; exact prod_pos fun i _ ↦ pow_pos (hs i) _
    have hl := log_le_log (div_pos (mul_pos (wpos hM 0) hmp) (wpos hM αJ))
      (by simpa [abs_of_pos hmp] using mul_abs_monomial_div_le_exp_assocFun hM s αJ)
    rw [log_exp, log_div (mul_pos (wpos hM 0) hmp).ne' (wpos hM αJ).ne',
      log_mul (wpos hM 0).ne' hmp.ne'] at hl
    have hB := le_sup' (fun J' : Finset (Fin d) ↦
      log (M (fun i ↦ if i ∈ J' then ⌈x i⌉₊ else 0) / M 0)) (mem_univ J)
    rw [log_div (wpos hM αJ).ne' (wpos hM 0).ne'] at hB; linarith
  refine isAnisoLogConvex_iff.mpr ⟨isPosSeq_iff.mpr (logConvexMinorant_pos hM),
    fun x ↦ log (M 0) + sSup (Sx x), ⟨fun _ hx _ hy _ _ ha hb _ i ↦
      add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)), fun x hx y hy a b ha hb hab ↦ ?_⟩,
    fun α ↦ ?_⟩
  · simp only [smul_eq_mul]
    have hsup : sSup (Sx (a • x + b • y)) ≤ a * sSup (Sx x) + b * sSup (Sx y) := by
      refine csSup_le (hne _) ?_; rintro _ ⟨s, hs, rfl⟩; dsimp only
      rw [show (∑ i : Fin d, (a • x + b • y) i * log (s i)) - assocFun M s =
        a * ((∑ i : Fin d, x i * log (s i)) - assocFun M s) +
        b * ((∑ i : Fin d, y i * log (s i)) - assocFun M s) by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
          simp_rw [mul_assoc, ← mul_sum]; linear_combination assocFun M s * hab]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup (hbdd x hx) ⟨s, hs, rfl⟩) ha)
        (mul_le_mul_of_nonneg_left (le_csSup (hbdd y hy) ⟨s, hs, rfl⟩) hb)
    linarith [show log (M 0) = a * log (M 0) + b * log (M 0) by rw [← add_mul, hab, one_mul]]
  · let xα : Fin d → ℝ := fun i ↦ (α i : ℝ)
    have hdp : 0 < logConvexMinorant M α / M 0 := div_pos (logConvexMinorant_pos hM α) (wpos hM 0)
    have hexp : ∀ s : Fin d → ℝ, (∀ i, 0 < s i) → exp ((∑ i : Fin d, xα i * log (s i)) -
        assocFun M s) = monomial s α / exp (assocFun M s) := fun s hs ↦ by
      rw [exp_sub, monomial_def, exp_sum]; congr 1
      exact prod_congr rfl fun i _ ↦ by rw [mul_comm, exp_mul, exp_log (hs i), rpow_natCast]
    have hse : sSup (Sx xα) = log (logConvexMinorant M α / M 0) := by
      refine le_antisymm (csSup_le (hne xα) ?_) ?_
      · rintro _ ⟨s, hs, rfl⟩; dsimp only
        rw [← exp_le_exp, hexp s hs, exp_log hdp, logConvexMinorant_def,
          mul_div_cancel_left₀ _ (wpos hM 0).ne']
        exact le_csSup ⟨_, (minorant_props hM α).2⟩ ⟨s, hs, rfl⟩
      · rw [← exp_le_exp, exp_log hdp, logConvexMinorant_def,
          mul_div_cancel_left₀ _ (wpos hM 0).ne']
        refine csSup_le (minorant_props hM α).1 ?_; rintro _ ⟨s, hs, rfl⟩; dsimp only
        rw [← hexp s hs, exp_le_exp]
        exact le_csSup (hbdd xα fun _ ↦ Nat.cast_nonneg _) ⟨s, hs, rfl⟩
    dsimp only; change log (M 0) + sSup (Sx xα) = _
    rw [hse, ← log_mul (wpos hM 0).ne' hdp.ne', mul_div_cancel₀ _ (wpos hM 0).ne']
/-- **Duality identity** `\eqref{assoweightfctinv}`: if $M$ is anisotropically log-convex and a
weight sequence, then $M^{\mathrm{lc}}_\alpha = M_\alpha$ for all $\alpha \in \mathbb{N}_0^d$. -/
theorem anisoLogConvex_eq_logConvexMinorant {d : ℕ} {M : MultiIndex d → ℝ}
    (hlc : IsAnisoLogConvex M) (hw : IsWeightSeq M) (α : MultiIndex d) :
    logConvexMinorant M α = M α := by
  classical
  refine le_antisymm (logConvexMinorant_le hw α) ?_
  rcases isAnisoLogConvex_iff.mp hlc with ⟨_, F, hFc, hFv⟩
  let xα : Fin d → ℝ := fun i ↦ (α i : ℝ); let Ip := {i : Fin d // α i ≠ 0}
  let emb : (Ip → ℝ) → (Fin d → ℝ) := fun u i ↦ if h : α i ≠ 0 then u ⟨i, h⟩ else 0
  let proj : (Fin d → ℝ) → (Ip → ℝ) := fun x j ↦ x j.1
  let Cp : Set (Ip → ℝ) := {u | ∀ j, 0 < u j}; let αp : Ip → ℝ := proj xα
  have hCo : IsOpen Cp := (show Cp = Set.univ.pi fun _ : Ip ↦ Ioi (0 : ℝ) by ext; simp [Cp]) ▸
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi
  have hFp : ConvexOn ℝ Cp (F ∘ emb) := ⟨fun _ hu _ hv _ _ ha hb hab j ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; simp [hab, hv j]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hu j)) (mul_nonneg hb (hv j).le),
    fun u hu v hv a b ha hb hab ↦ by
      dsimp only [Function.comp_apply]
      rw [show emb (a • u + b • v) = a • emb u + b • emb v by
        ext i; simp only [emb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring]
      exact hFc.2 (fun i ↦ by dsimp only [emb]; split_ifs with h; exacts [(hu ⟨i, h⟩).le, le_rfl])
        (fun i ↦ by dsimp only [emb]; split_ifs with h; exacts [(hv ⟨i, h⟩).le, le_rfl])
        ha hb hab⟩
  have hαm : αp ∈ Cp := fun j ↦ Nat.cast_pos.mpr (Nat.pos_of_ne_zero j.2)
  have heα : emb αp = xα := by ext i; by_cases h : α i = 0 <;> simp [emb, αp, proj, xα, h]
  have hUo : IsOpen {p : (Ip → ℝ) × ℝ | p.1 ∈ Cp ∧ (F ∘ emb) p.1 < p.2} := by
    rw [isOpen_iff_mem_nhds]; rintro ⟨u, y⟩ ⟨hu, huy⟩
    have hc := (hFp.continuousOn_interior.mono (interior_maximal subset_rfl hCo)).continuousAt
      (hCo.mem_nhds hu)
    exact Filter.inter_mem ((hCo.preimage continuous_fst).mem_nhds hu)
      ((hc.comp (continuous_fst.continuousAt (x := (u, y)))).eventually_lt
        continuous_snd.continuousAt huy)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hFp.convex_strict_epigraph hUo
    (by simp : (αp, (F ∘ emb) αp) ∉ _)
  let c : ℝ := f (0, 1)
  have hfe : ∀ u r, f (u, r) = f (u, 0) + c * r := fun u r ↦ by
    rw [show (u, r) = (u, (0 : ℝ)) + r • ((0 : Ip → ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, mul_comm r c]
  have hcp : 0 < c := by
    have h1 := hf (αp, (F ∘ emb) αp + 1) ⟨hαm, lt_add_one _⟩
    rw [show (αp, (F ∘ emb) αp + 1) = (αp, (F ∘ emb) αp) + (0, 1) by ext <;> simp, map_add] at h1
    linarith
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ -f (proj x, 0) / c
      map_add' := fun x y ↦ by
        rw [show (proj (x + y), (0 : ℝ)) = (proj x, 0) + (proj y, 0) by ext <;> simp [proj],
          map_add]; ring
      map_smul' := fun a x ↦ by
        rw [show (proj (a • x), (0 : ℝ)) = a • (proj x, (0 : ℝ)) by ext <;> simp [proj],
          map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  let v : Fin d → ℝ := fun i ↦ L (fun j ↦ if i = j then 1 else 0)
  have hLv : ∀ x : Fin d → ℝ, L x = ∑ i : Fin d, x i * v i := fun x ↦ by
    rw [← (pi_eq_sum_univ x).symm]; simp [map_sum, map_smul, smul_eq_mul, v]
  have hv0 : ∀ i, α i = 0 → v i = 0 := fun i hi ↦ by
    have hp : (proj (fun j ↦ if i = j then (1 : ℝ) else 0), (0 : ℝ)) = 0 :=
      Prod.ext (funext fun j ↦ by simp [proj, show i ≠ j.1 from fun h ↦ j.2 (h ▸ hi)]) rfl
    simp [v, L, hp]
  have hfl : ∀ β : MultiIndex d, (∀ i, α i = 0 → β i = 0) →
      ∑ i : Fin d, ((β i : ℝ) - xα i) * v i ≤ log (M β) - log (M α) := fun β hβ ↦ by
    let uβ : Ip → ℝ := proj fun i ↦ (β i : ℝ)
    have heβ : emb uβ = fun i ↦ (β i : ℝ) := by
      ext i; by_cases h : α i = 0 <;> simp [emb, uβ, proj, h, hβ i]
    have hlc' : f (αp, 0) + c * log (M α) ≤ f (uβ, 0) + c * log (M β) := by
      let g : ℝ → (Ip → ℝ) × ℝ := fun δ ↦
        ((1 - δ) • uβ + δ • αp, (1 - δ) * log (M β) + δ * log (M α) + δ)
      have ht := ((f.continuous.comp (by fun_prop) : Continuous fun δ ↦ f (g δ)).tendsto 0
        ).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have hg0 : f (g 0) = f (uβ, 0) + c * log (M β) := by simpa [g] using hfe uβ (log (M β))
      change Tendsto (fun δ ↦ f (g δ)) (𝓝[>] 0) (𝓝 (f (g 0))) at ht; rw [hg0] at ht
      refine ge_of_tendsto ht (eventually_nhdsWithin_iff.mpr (Eventually.mono
        (Iio_mem_nhds zero_lt_one) fun δ hδ1 hδ0 ↦ ?_))
      let uδ : Ip → ℝ := (1 - δ) • uβ + δ • αp
      have huδ : uδ ∈ Cp := fun j ↦ add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith [mem_Iio.mp hδ1]) (Nat.cast_nonneg _)) (mul_pos hδ0 (hαm j))
      have hFδ : F (emb uδ) ≤ (1 - δ) * log (M β) + δ * log (M α) := by
        rw [show emb uδ = (1 - δ) • (fun i ↦ (β i : ℝ)) + δ • xα by
          rw [← heβ, ← heα]; ext i
          simp only [uδ, emb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring,
          ← hFv β, ← hFv α]
        exact hFc.2 (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
          (by linarith [mem_Iio.mp hδ1]) hδ0.le (by ring)
      have hlt := hf (g δ) ⟨huδ, by
        change F (emb uδ) < _; dsimp only [g]; linarith [mem_Ioi.mp hδ0]⟩
      rw [Function.comp_apply, heα, hFv α, hfe αp (log (M α))] at hlt; exact hlt.le
    rw [← hLv fun i ↦ (β i : ℝ) - xα i]; change -f (proj fun i ↦ (β i : ℝ) - xα i, 0) / c ≤ _
    rw [div_le_iff₀ hcp, show (proj fun i ↦ (β i : ℝ) - xα i, (0 : ℝ)) = (uβ, 0) - (αp, 0) by
      ext <;> simp [proj, uβ, αp, xα], map_sub]; linarith
  let B₀ : ℝ := 1 + ∑ i : Fin d, |v i|
  obtain ⟨K, hK⟩ := exists_pow_le_of_isWeightSeq hw (exp_pos B₀).le
  let m₀ : ℝ := min 0 ((iicFinset (fun _ : Fin d ↦ max K 1)).inf' ⟨0, zero_mem_iicFinset _⟩
    fun β ↦ log (M β) - ∑ i, (β i : ℝ) * v i)
  let R : ℝ := max 0 (log (M α) - (∑ i : Fin d, xα i * v i) - m₀)
  let s : Fin d → ℝ := fun i ↦ exp (if α i ≠ 0 then v i else -R)
  have hmp : ∀ γ : MultiIndex d, 0 < monomial s γ := fun γ ↦ by
    rw [monomial_def]; exact prod_pos fun i _ ↦ pow_pos (exp_pos _) _
  have hlm : ∀ γ : MultiIndex d, log (monomial s γ) =
      ∑ i : Fin d, (γ i : ℝ) * (if α i ≠ 0 then v i else -R) := fun γ ↦ by
    rw [monomial_def, log_prod fun i _ ↦ (pow_pos (exp_pos _) _).ne']
    exact sum_congr rfl fun i _ ↦ by rw [log_pow, log_exp]
  have hlα : log (monomial s α) = ∑ i : Fin d, xα i * v i := by
    rw [hlm α]; exact sum_congr rfl fun i _ ↦ by by_cases h : α i = 0 <;> simp [h, xα, hv0]
  have hω : assocFun M s ≤ log (M 0 * monomial s α / M α) := by
    rw [← EReal.coe_le_coe_iff, coe_assocFun_eq_assocFunEReal hw, assocFunEReal_def]
    refine iSup_le fun β ↦ ?_; split_ifs with h0; · exact bot_le
    rw [EReal.coe_le_coe_iff, abs_of_pos (hmp β),
      log_div (mul_pos (wpos hw 0) (hmp β)).ne' (wpos hw β).ne',
      log_mul (wpos hw 0).ne' (hmp β).ne',
      log_div (mul_pos (wpos hw 0) (hmp α)).ne' (wpos hw α).ne',
      log_mul (wpos hw 0).ne' (hmp α).ne', hlα]
    by_cases hfc : ∀ i, α i = 0 → β i = 0
    · have hlβ : log (monomial s β) = ∑ i : Fin d, (β i : ℝ) * v i := by
        rw [hlm β]; exact sum_congr rfl fun i _ ↦ by by_cases h : α i = 0 <;> simp [h, hfc i, hv0]
      have hf' := hfl β hfc; simp_rw [sub_mul, sum_sub_distrib] at hf'; rw [hlβ]; linarith
    · push Not at hfc; obtain ⟨i₀, hi0, hine⟩ := hfc; have hRn : 0 ≤ R := le_max_left _ _
      have hdrop : log (monomial s β) ≤ (∑ i : Fin d, (β i : ℝ) * v i) - R := by
        rw [hlm β]
        have hsub : (∑ i : Fin d, (β i : ℝ) * (if α i ≠ 0 then v i else -R)) -
            ∑ i : Fin d, (β i : ℝ) * v i = ∑ i, if α i = 0 then -(β i : ℝ) * R else 0 := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun i _ ↦ by by_cases h : α i = 0 <;> simp [hv0, h]
        have hleR : (∑ i : Fin d, if α i = 0 then -(β i : ℝ) * R else 0) ≤ -R := by
          rw [← add_sum_erase _ _ (mem_univ i₀), ite_eq_left hi0]
          have hr : ∑ i ∈ univ.erase i₀, (if α i = 0 then -(β i : ℝ) * R else 0) ≤ 0 :=
            sum_nonpos fun i _ ↦ by split_ifs <;> nlinarith [Nat.cast_nonneg (α := ℝ) (β i)]
          nlinarith [Nat.one_le_cast (α := ℝ).mpr (Nat.pos_of_ne_zero hine)]
        linarith
      have hbg : m₀ ≤ log (M β) - ∑ i : Fin d, (β i : ℝ) * v i := by
        by_cases hd : max K 1 ≤ β.degree
        · have hlg := log_le_log (pow_pos (exp_pos B₀) β.degree) (hK β hd)
          rw [log_pow, log_exp, mul_comm] at hlg
          have hvl : ∑ i : Fin d, (β i : ℝ) * v i ≤ B₀ * (β.degree : ℝ) := calc
            ∑ i, (β i : ℝ) * v i ≤ ∑ i, (β.degree : ℝ) * |v i| := sum_le_sum fun i _ ↦
              (le_abs_self _).trans (by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (apply_le_degree β i))
                  (abs_nonneg _))
            _ = (β.degree : ℝ) * ∑ i, |v i| := (mul_sum ..).symm
            _ ≤ B₀ * (β.degree : ℝ) := by
              rw [mul_comm B₀]; exact mul_le_mul_of_nonneg_left
                (by dsimp only [B₀]; linarith) (Nat.cast_nonneg _)
          exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (inf'_le _ (mem_iicFinset_iff.mpr fun i ↦
            (apply_le_degree β i).trans (by omega)))
      linarith [le_max_right (0 : ℝ) (log (M α) - (∑ i : Fin d, xα i * v i) - m₀)]
  have hexp := exp_le_exp.mpr hω
  rw [exp_log (div_pos (mul_pos (wpos hw 0) (hmp α)) (wpos hw α)),
    le_div_iff₀ (wpos hw α)] at hexp
  rw [logConvexMinorant_def]
  exact (show M α ≤ M 0 * (monomial s α / exp (assocFun M s)) by
    rw [← mul_div_assoc, le_div_iff₀ (exp_pos _)]; linarith).trans
    (mul_le_mul_of_nonneg_left (le_csSup ⟨_, (minorant_props hw α).2⟩ ⟨s, fun _ ↦ exp_pos _, rfl⟩)
      (wpos hw 0).le)
/-- 1D duality identity: $m_p = m_0 \sup_{s > 0} s^p \exp(-\omega_m(s))$, $p \in \mathbb{N}$. -/
theorem logConvex1D_eq_sSup {m : ℕ → ℝ} (hlc : IsLogConvex1D m) (hw : IsWeightSeq1D m) (p : ℕ) :
    m p = m 0 * sSup ((fun s : ℝ ↦ s ^ p / exp (assocFun1D m s)) '' Ioi 0) := by
  have heq := anisoLogConvex_eq_logConvexMinorant (isAnisoLogConvex_isotropicLift_iff.mpr hlc)
    (isWeightSeq_isotropicLift_iff.mpr hw) (fun _ : Fin 1 ↦ p)
  have himg : ((fun s : Fin 1 → ℝ ↦ monomial s (fun _ : Fin 1 ↦ p) /
        exp (assocFun (isotropicLift (d := 1) m) s)) '' {s : Fin 1 → ℝ | ∀ i, 0 < s i}) =
      (fun s : ℝ ↦ s ^ p / exp (assocFun1D m s)) '' Ioi 0 := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, mem_ofPred_eq]
    refine ⟨fun ⟨s, hs, hy⟩ ↦ ⟨s 0, hs 0, ?_⟩, fun ⟨s, hs, hy⟩ ↦ ⟨fun _ ↦ s, fun _ ↦ hs, ?_⟩⟩
    · rw [← hy, assocFun1D_def, monomial_def, Fin.prod_univ_one,
        show (fun _ : Fin 1 ↦ s 0) = s by ext i; fin_cases i; rfl]
    · simpa [assocFun1D_def, monomial_def] using hy
  rw [logConvexMinorant_def, isotropicLift_apply, isotropicLift_apply, degree_def,
    Fin.sum_univ_one, himg] at heq; exact heq.symm

/-! ### Growth Inclusion Characterization and Gevrey Equivalence -/

/-- Finiteness of `assocFunEReal N t` everywhere implies `IsWeightSeq N`. -/
theorem isWeightSeq_of_assocFunEReal_lt_top {d : ℕ} {N : MultiIndex d → ℝ} (hN : IsPosSeq N)
    (hfin : ∀ t : Fin d → ℝ, assocFunEReal N t < ⊤) : IsWeightSeq N := by
  rw [isPosSeq_iff] at hN; refine isWeightSeq_iff.mpr ⟨isPosSeq_iff.mpr hN, ?_⟩
  rw [tendsto_atTop]; intro B; let R := max 1 (2 * B)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let t : Fin d → ℝ := fun _ ↦ R; let C := (assocFunEReal N t).toReal
  have hcb : ∀ α : MultiIndex d, R ^ α.degree * (N 0 / exp C) ≤ N α := fun α ↦ by
    have hm : monomial (fun i ↦ |t i|) α ≠ 0 := by
      rw [monomial_def]; exact (prod_pos fun _ _ ↦ pow_pos (abs_pos.mpr hR.ne') _).ne'
    have hl : log (N 0 * |monomial t α| / N α) ≤ C := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hfin t).ne
        (lt_of_lt_of_le EReal.bot_lt_zero (assocFunEReal_nonneg N t)).ne', assocFunEReal_def]
      exact le_iSup_of_le α (by simp [hm])
    have he := exp_le_exp.mpr hl
    rw [show |monomial t α| = R ^ α.degree by
        rw [abs_monomial, monomial_def, degree_def]; simp_rw [t, abs_of_pos hR]
        rw [prod_pow_eq_pow_sum],
      exp_log (div_pos (mul_pos (hN 0) (pow_pos hR _)) (hN α)), div_le_iff₀ (hN α)] at he
    rw [mul_div_assoc', div_le_iff₀ (exp_pos C)]; linarith
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_const_inv_pow (div_pos (hN 0)
    (exp_pos C))).eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  rw [atTopDegree_def, eventually_comap, eventually_atTop]; refine ⟨max K 1, fun p hp α hα ↦ ?_⟩
  have hpp : (0 : ℝ) < α.degree := Nat.cast_pos.mpr (by omega)
  have hr := rpow_le_rpow (mul_nonneg (pow_nonneg hR.le _) (div_nonneg (hN 0).le (exp_pos C).le))
    (hcb α) (inv_nonneg.mpr hpp.le)
  rw [mul_rpow (pow_nonneg hR.le _) (div_pos (hN 0) (exp_pos C)).le,
    ← rpow_natCast, ← rpow_mul hR.le, mul_inv_cancel₀ hpp.ne', rpow_one] at hr
  exact ((by linarith [le_max_right (1 : ℝ) (2 * B)] : B ≤ R * (1 / 2)).trans
    (mul_le_mul_of_nonneg_left (hα ▸ hK p (by omega)) hR.le)).trans hr
/-- Extended-real associated-weight domination implies `IsWeightSeq N`. -/
theorem isWeightSeq_of_assocFunEReal_le {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsPosSeq N) (hle : ∃ C ≥ (1 : ℝ), ∃ h > (0 : ℝ),
      ∀ t : Fin d → ℝ, assocFunEReal N t ≤ assocFunEReal M (h • t) + (C : EReal)) :
    IsWeightSeq N := by
  obtain ⟨C, _, h, _, hb⟩ := hle
  refine isWeightSeq_of_assocFunEReal_lt_top hN fun t ↦ lt_of_le_of_lt (hb t) ?_
  rw [← coe_assocFun_eq_assocFunEReal hM, ← EReal.coe_add]; exact EReal.coe_lt_top _
private lemma assocFun_le_of_ereal {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsWeightSeq N) {h C : ℝ} (hb : ∀ t : Fin d → ℝ,
      assocFunEReal N t ≤ assocFunEReal M (h • t) + (C : EReal)) (t : Fin d → ℝ) :
    assocFun N t ≤ assocFun M (h • t) + C := by
  rw [← EReal.coe_le_coe_iff, coe_assocFun_eq_assocFunEReal hN, EReal.coe_add,
    coe_assocFun_eq_assocFunEReal hM]; exact hb t
/-- `Lemma \ref{inclusioncharacterizationlemma}` (i), "moreover" big-O part: if $M$ is a weight
sequence, $N$ is positive, and $M \preceq N$, then $N$ is also a weight sequence. -/
theorem isWeightSeq_of_seqLeGrowth {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsPosSeq N) (hMN : SeqLeGrowth M N) : IsWeightSeq N := by
  obtain ⟨h, hh, hb⟩ := seqLeGrowth_iff.mp hMN
  let C := max 1 (log (h * N 0 / M 0)); have hh0 : 0 < h := lt_of_lt_of_le zero_lt_one hh
  exact isWeightSeq_of_assocFunEReal_le hM hN ⟨C, le_max_left _ _, h, hh0, fun t ↦
    (assocFunEReal_le_mul hM hN hh0 hh0
      (fun α ↦ (hb α).trans_eq (by rw [pow_succ', mul_assoc])) t).trans
      (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (le_max_right (1 : ℝ) _)))⟩
/-- `Lemma \ref{inclusioncharacterizationlemma}` (i), "moreover" little-o part: if $M$ is a
weight sequence, $N$ is positive, and $M \vartriangleleft N$, then $N$ is also a weight sequence. -/
theorem isWeightSeq_of_seqLittleO {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsPosSeq N) (hMN : SeqLittleO M N) : IsWeightSeq N :=
  isWeightSeq_of_seqLeGrowth hM hN (hMN.seqLeGrowth hN)
/-- `Lemma \ref{inclusioncharacterizationlemma}` (i), big-O part: $M \preceq N$ implies
$\omega_N(t) \le \omega_M(ht) + C$. -/
theorem inclusioncharacterization_le {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsPosSeq N) (hMN : SeqLeGrowth M N) :
    ∃ C ≥ (1 : ℝ), ∃ h ≥ (1 : ℝ), ∀ t : Fin d → ℝ, assocFun N t ≤ assocFun M (h • t) + C := by
  obtain ⟨h, hh, hb⟩ := seqLeGrowth_iff.mp hMN
  let C := max 1 (log (h * N 0 / M 0)); have hh0 : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hb' : ∀ t, assocFunEReal N t ≤ assocFunEReal M (h • t) + (C : EReal) := fun t ↦
    (assocFunEReal_le_mul hM hN hh0 hh0
      (fun α ↦ (hb α).trans_eq (by rw [pow_succ', mul_assoc])) t).trans
      (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (le_max_right (1 : ℝ) _)))
  exact ⟨C, le_max_left _ _, h, hh,
    assocFun_le_of_ereal hM (isWeightSeq_of_seqLeGrowth hM hN hMN) hb'⟩
/-- `Lemma \ref{inclusioncharacterizationlemma}` (i), little-o part: $M \vartriangleleft N$ gives
$\forall h > 0, \exists C \ge 1, \forall t, \omega_N(t) \le \omega_M(ht) + C$. -/
theorem inclusioncharacterization_littleO {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsPosSeq N) (hMN : SeqLittleO M N) :
    ∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t : Fin d → ℝ, assocFun N t ≤ assocFun M (h • t) + C := by
  intro h hh; obtain ⟨C₀, hC₀, hb⟩ := seqLittleO_iff.mp hMN h hh
  let C := max 1 (log (C₀ * N 0 / M 0))
  have hb' : ∀ t, assocFunEReal N t ≤ assocFunEReal M (h • t) + (C : EReal) := fun t ↦
    (assocFunEReal_le_mul hM hN hh (lt_of_lt_of_le zero_lt_one hC₀) hb t).trans
      (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (le_max_right (1 : ℝ) _)))
  exact ⟨C, le_max_left _ _,
    assocFun_le_of_ereal hM (isWeightSeq_of_seqLittleO hM hN hMN) hb'⟩
private lemma mul_pow_le_assocFun {d : ℕ} {M N : MultiIndex d → ℝ} (hMlc : IsAnisoLogConvex M)
    (hMw : IsWeightSeq M) (hNw : IsWeightSeq N) {h C : ℝ} (hh : 0 < h)
    (hle : ∀ t : Fin d → ℝ, assocFun N t ≤ assocFun M (h • t) + C) (α : MultiIndex d) :
    M α ≤ (M 0 * exp C / N 0) * h ^ α.degree * N α := by
  have hM0 := wpos hMw 0; have hN0 := wpos hNw 0
  have hsM := minorant_props hMw α; have hsN := minorant_props hNw α
  have hsup :
      sSup ((fun u : Fin d → ℝ ↦ monomial u α / exp (assocFun M u)) '' {u | ∀ i, 0 < u i}) ≤
      (exp C * h ^ α.degree) *
      sSup ((fun s : Fin d → ℝ ↦ monomial s α / exp (assocFun N s)) '' {s | ∀ i, 0 < s i}) := by
    refine csSup_le hsM.1 ?_; rintro _ ⟨u, hu, rfl⟩; let s : Fin d → ℝ := h⁻¹ • u
    have hs : ∀ i, 0 < s i := fun i ↦ mul_pos (inv_pos.mpr hh) (hu i)
    have hmon : monomial u α = h ^ α.degree * monomial s α := by
      simp only [s, monomial_smul, inv_pow, ← mul_assoc,
        mul_inv_cancel₀ (pow_pos hh _).ne', one_mul]
    have hexp : exp (assocFun N s) ≤ exp C * exp (assocFun M u) := by
      rw [← exp_add, add_comm C, ← show h • s = u by
        ext i; simp [s, smul_eq_mul, mul_inv_cancel_left₀ hh.ne']]
      exact exp_le_exp.mpr (hle s)
    have hmn : 0 ≤ monomial s α := by
      rw [monomial_def]; exact prod_nonneg fun i _ ↦ pow_nonneg (hs i).le _
    exact (show monomial u α / exp (assocFun M u) ≤
        (exp C * h ^ α.degree) * (monomial s α / exp (assocFun N s)) by
      rw [hmon, mul_div_assoc', div_le_div_iff₀ (exp_pos _) (exp_pos _)]
      nlinarith [mul_nonneg (pow_nonneg hh.le α.degree) hmn]).trans
      (mul_le_mul_of_nonneg_left (le_csSup ⟨_, hsN.2⟩ ⟨s, hs, rfl⟩) (by positivity))
  have hNl := logConvexMinorant_le hNw α; rw [logConvexMinorant_def] at hNl
  rw [← anisoLogConvex_eq_logConvexMinorant hMlc hMw α, logConvexMinorant_def]
  exact ((mul_le_mul_of_nonneg_left hsup hM0.le).trans_eq (by field_simp [hN0.ne'])).trans
    (mul_le_mul_of_nonneg_left hNl (by positivity))
/-- `Lemma \ref{inclusioncharacterizationlemma}` (ii), big-O converse for log-convex weight
sequences. -/
theorem inclusioncharacterization_le_of_logConvex {d : ℕ} {M N : MultiIndex d → ℝ}
    (hMlc : IsAnisoLogConvex M) (hMw : IsWeightSeq M) (hNw : IsWeightSeq N)
    (hle : ∃ C ≥ (1 : ℝ), ∃ h ≥ (1 : ℝ),
      ∀ t : Fin d → ℝ, assocFun N t ≤ assocFun M (h • t) + C) : SeqLeGrowth M N := by
  obtain ⟨C, _, h, hh, hb⟩ := hle
  refine seqLeGrowth_iff.mpr ⟨max h (max 1 (M 0 * exp C / N 0)),
    le_trans (le_max_left _ _) (le_max_right _ _), fun α ↦ ?_⟩
  refine (mul_pow_le_assocFun hMlc hMw hNw (lt_of_lt_of_le zero_lt_one hh) hb α).trans ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _))
    (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _) (by positivity)
    (le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_right _ _)))) (wpos hNw α).le
/-- `Lemma \ref{inclusioncharacterizationlemma}` (ii), extended-real big-O converse yielding both
$M \preceq N$ and `IsWeightSeq N`. -/
theorem inclusioncharacterization_le_of_logConvex_ereal {d : ℕ} {M N : MultiIndex d → ℝ}
    (hMlc : IsAnisoLogConvex M) (hMw : IsWeightSeq M) (hN : IsPosSeq N)
    (hle : ∃ C ≥ (1 : ℝ), ∃ h ≥ (1 : ℝ),
      ∀ t : Fin d → ℝ, assocFunEReal N t ≤ assocFunEReal M (h • t) + (C : EReal)) :
    SeqLeGrowth M N ∧ IsWeightSeq N := by
  obtain ⟨C, hC, h, hh, hb⟩ := hle
  have hNw := isWeightSeq_of_assocFunEReal_le hMw hN ⟨C, hC, h, lt_of_lt_of_le zero_lt_one hh, hb⟩
  exact ⟨inclusioncharacterization_le_of_logConvex hMlc hMw hNw
    ⟨C, hC, h, hh, assocFun_le_of_ereal hMw hNw hb⟩, hNw⟩
/-- `Lemma \ref{inclusioncharacterizationlemma}` (ii), little-o converse for log-convex weight
sequences. -/
theorem inclusioncharacterization_littleO_of_logConvex {d : ℕ} {M N : MultiIndex d → ℝ}
    (hMlc : IsAnisoLogConvex M) (hMw : IsWeightSeq M) (hNw : IsWeightSeq N)
    (hlo : ∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ),
      ∀ t : Fin d → ℝ, assocFun N t ≤ assocFun M (h • t) + C) : SeqLittleO M N := by
  rw [seqLittleO_iff]; intro h hh; obtain ⟨C, _, hb⟩ := hlo h hh
  exact ⟨max 1 (M 0 * exp C / N 0), le_max_left _ _, fun α ↦
    (mul_pow_le_assocFun hMlc hMw hNw hh hb α).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh.le _)) (wpos hNw α).le)⟩
/-- `Lemma \ref{inclusioncharacterizationlemma}` (ii), extended-real little-o converse yielding
both $M \vartriangleleft N$ and `IsWeightSeq N`. -/
theorem inclusioncharacterization_littleO_of_logConvex_ereal {d : ℕ} {M N : MultiIndex d → ℝ}
    (hMlc : IsAnisoLogConvex M) (hMw : IsWeightSeq M) (hN : IsPosSeq N)
    (hlo : ∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ),
      ∀ t : Fin d → ℝ, assocFunEReal N t ≤ assocFunEReal M (h • t) + (C : EReal)) :
    SeqLittleO M N ∧ IsWeightSeq N := by
  obtain ⟨C₁, hC₁, hb₁⟩ := hlo 1 zero_lt_one
  have hNw := isWeightSeq_of_assocFunEReal_le hMw hN ⟨C₁, hC₁, 1, zero_lt_one, hb₁⟩
  refine ⟨inclusioncharacterization_littleO_of_logConvex hMlc hMw hNw fun h hh ↦ ?_, hNw⟩
  obtain ⟨C, hC, hb⟩ := hlo h hh; exact ⟨C, hC, assocFun_le_of_ereal hMw hNw hb⟩
/-- 1D forward growth domination on associated functions. -/
theorem assocFun1D_le_of_seqLeGrowth1D {m n : ℕ → ℝ} (hm : IsWeightSeq1D m) (hn : IsPosSeq1D n)
    (hmn : SeqLeGrowth1D m n) :
    ∃ C ≥ (1 : ℝ), ∃ h ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), assocFun1D n t ≤ assocFun1D m (h * t) + C := by
  obtain ⟨C, hC, h, hh, hb⟩ := inclusioncharacterization_le (isWeightSeq_isotropicLift_iff.mpr hm)
    (isPosSeq_isotropicLift_iff.mpr hn) (seqLeGrowth_isotropicLift_iff (d := 1).mpr hmn)
  exact ⟨C, hC, h, hh, fun t _ ↦ by simpa only [assocFun1D_def,
    show h • (fun _ : Fin 1 ↦ t) = fun _ ↦ h * t by ext; simp [smul_eq_mul]] using hb (fun _ ↦ t)⟩
private lemma assocFun1D_lift_bound {m n : ℕ → ℝ} {h C : ℝ} (hh : 0 < h)
    (hb : ∀ t ≥ (0 : ℝ), assocFun1D n t ≤ assocFun1D m (h * t) + C) (t : Fin 1 → ℝ) :
    assocFun (isotropicLift (d := 1) n) t ≤ assocFun (isotropicLift (d := 1) m) (h • t) + C := by
  have h1 := hb |t 0| (abs_nonneg _)
  rw [assocFun1D_abs, ← abs_of_pos hh, ← abs_mul, assocFun1D_abs] at h1
  rw [show h • t = fun _ ↦ h * t 0 by ext i; fin_cases i; simp [smul_eq_mul]]
  simpa only [assocFun1D_def, ← show t = fun _ ↦ t 0 by ext i; fin_cases i; rfl] using h1
/-- 1D converse growth domination from associated functions for log-convex weight sequences. -/
theorem seqLeGrowth1D_of_assocFun1D {m n : ℕ → ℝ} (hmlc : IsLogConvex1D m) (hmw : IsWeightSeq1D m)
    (hnw : IsWeightSeq1D n) (hle : ∃ C ≥ (1 : ℝ), ∃ h ≥ (1 : ℝ),
      ∀ t ≥ (0 : ℝ), assocFun1D n t ≤ assocFun1D m (h * t) + C) : SeqLeGrowth1D m n := by
  obtain ⟨C, hC, h, hh, hb⟩ := hle
  exact seqLeGrowth_isotropicLift_iff (d := 1).mp (inclusioncharacterization_le_of_logConvex
    (isAnisoLogConvex_isotropicLift_iff.mpr hmlc) (isWeightSeq_isotropicLift_iff.mpr hmw)
    (isWeightSeq_isotropicLift_iff.mpr hnw)
    ⟨C, hC, h, hh, assocFun1D_lift_bound (lt_of_lt_of_le zero_lt_one hh) hb⟩)
/-- 1D little-o equivalence between `SeqLittleO1D m n` and `WeightFunLittleOComp`. -/
theorem seqLittleO1D_iff_assocFun1D_comp {m n : ℕ → ℝ} (hmlc : IsLogConvex1D m)
    (hmw : IsWeightSeq1D m) (hnw : IsWeightSeq1D n) :
    SeqLittleO1D m n ↔ WeightFunLittleOComp (assocFun1D m) (assocFun1D n) := by
  rw [weightFunLittleOComp_iff]; refine ⟨fun hmn h hh ↦ ?_, fun hcomp ↦ ?_⟩
  · obtain ⟨C, hC, hb⟩ := inclusioncharacterization_littleO
      (isWeightSeq_isotropicLift_iff.mpr hmw)
      (isPosSeq_isotropicLift_iff.mpr (isWeightSeq1D_iff.mp hnw).1)
      (seqLittleO_isotropicLift_iff (d := 1).mpr hmn) h hh
    exact ⟨C, hC, fun t _ ↦ by
      simpa only [assocFun1D_def, show h • (fun _ : Fin 1 ↦ t) = fun _ ↦ h * t by
        ext; simp [smul_eq_mul]] using hb (fun _ ↦ t)⟩
  · refine seqLittleO_isotropicLift_iff (d := 1).mp
      (inclusioncharacterization_littleO_of_logConvex
        (isAnisoLogConvex_isotropicLift_iff.mpr hmlc) (isWeightSeq_isotropicLift_iff.mpr hmw)
        (isWeightSeq_isotropicLift_iff.mpr hnw) fun h hh ↦ ?_)
    obtain ⟨C, hC, hb⟩ := hcomp h hh; exact ⟨C, hC, assocFun1D_lift_bound hh hb⟩
/-- Gevrey associated weight equivalence: $\omega_{\mathbf{G}^s} \sim \mathrm{id}^{1/s}$,
$s > 0$. -/
theorem weightFunEquiv_assocFun1D_gevreySeq {s : ℝ} (hs : 0 < s) :
    WeightFunEquiv (assocFun1D (gevreySeq s)) (gevreyWeightFun s) := by
  have hw : IsWeightSeq1D (gevreySeq s) := (isLCSeq_iff.mp (isLCSeq_gevreySeq hs)).2.2
  have hfp : ∀ p : ℕ, (p.factorial : ℝ) ≤ (p : ℝ) ^ p := fun p ↦ by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih.trans (pow_le_pow_left₀ (Nat.cast_nonneg p)
        (by exact_mod_cast Nat.le_succ p) p)) (Nat.cast_nonneg _)
  rw [weightFunEquiv_iff, weightFunLe_iff, weightFunLe_iff]
  refine ⟨⟨max 1 (4 / (s * log 2)), le_max_left _ _, ?_⟩, ⟨max 1 s, le_max_left _ _, ?_⟩⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_rpow_atTop (one_div_pos.mpr hs)).eventually_ge_atTop 4] with t ht ht4
    rw [gevreyWeightFun_of_pos ht]; let p : ℕ := ⌊t ^ (1 / s) / 2⌋₊
    have hpl : (p : ℝ) ≤ t ^ (1 / s) / 2 := Nat.floor_le (by positivity)
    have hpg : t ^ (1 / s) / 4 ≤ p := by linarith [Nat.lt_floor_add_one (t ^ (1 / s) / 2)]
    have hpp : (0 : ℝ) < p := by linarith
    have htg : (2 : ℝ) ^ (s * p) ≤ gevreySeq s 0 * |t| ^ p / gevreySeq s p := by
      rw [gevreySeq_zero, one_mul, abs_of_pos ht, gevreySeq_def,
        le_div_iff₀ (rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) s)]
      have hfl : (p.factorial : ℝ) ^ s ≤ t ^ p / (2 : ℝ) ^ (s * p) :=
        ((rpow_le_rpow (Nat.cast_nonneg _) (hfp p) hs.le).trans_eq
          (by rw [← rpow_natCast, ← rpow_mul hpp.le])).trans
          ((rpow_le_rpow hpp.le hpl (mul_nonneg hpp.le hs.le)).trans_eq (by
            rw [div_rpow (rpow_nonneg ht.le _) zero_le_two, ← rpow_mul ht.le,
              show (1 / s) * ((p : ℝ) * s) = (p : ℝ) by field_simp [hs.ne'],
              rpow_natCast, mul_comm (p : ℝ) s]))
      exact (mul_le_mul_of_nonneg_left hfl (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    have h1 := log_le_log (rpow_pos_of_pos zero_lt_two _) htg; rw [log_rpow zero_lt_two] at h1
    have hlg : s * (p : ℝ) * log 2 ≤ assocFun1D (gevreySeq s) t :=
      (by linarith : s * (p : ℝ) * log 2 ≤ _).trans (le_assocFun1D hw ht.ne' p)
    have hl2 : 0 < s * log 2 := mul_pos hs (log_pos (by norm_num))
    exact ((by field_simp [hl2.ne'] : t ^ (1 / s) =
      (4 / (s * log 2)) * ((t ^ (1 / s) / 4) * (s * log 2))).trans_le
      (mul_le_mul (le_max_right _ _) ((mul_le_mul_of_nonneg_right hpg hl2.le).trans
        (by linarith)) (by positivity) (by positivity)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [gevreyWeightFun_of_pos ht, assocFun1D_eq_sSup hw ht.ne']
    refine csSup_le (range_nonempty _) ?_; rintro _ ⟨p, rfl⟩; dsimp only
    rw [gevreySeq_zero, one_mul, abs_of_pos ht, gevreySeq_def]
    have hr := rpow_le_rpow (by positivity)
      (pow_div_factorial_le_exp (t ^ (1 / s)) (rpow_nonneg ht.le _) p) hs.le
    rw [div_rpow (pow_nonneg (rpow_nonneg ht.le _) p) (Nat.cast_nonneg _),
      ← rpow_natCast (t ^ (1 / s)), ← rpow_mul ht.le, ← rpow_mul ht.le, mul_assoc,
      show (1 / s) * ((p : ℝ) * s) = (p : ℝ) by field_simp [hs.ne'],
      rpow_natCast, ← exp_mul, mul_comm (t ^ (1 / s)) s] at hr
    have hp : 0 < t ^ p / (p.factorial : ℝ) ^ s := by
      rw [← gevreySeq_def]; exact div_pos (pow_pos ht p) (gevreySeq_pos s p)
    exact ((log_le_log hp hr).trans_eq (log_exp _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg ht.le _))
end Papers.arxiv_2607_28112
