module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import Papers.arxiv_2607_16890.SubfieldCore
import Mathlib.Tactic.FieldSimp

/-!
# Refined Decoders: Expand-Reduce-Expand (ERE) and Filtered ERE

Formalization of Section 4 of Ermes Franch, Chunlei Li, and Angelica Piccirillo,
*"Decoding Desarguesian spread codes beyond half minimum distance"* (`arXiv:2607.16890v1`),
covering the Expand-Reduce-Expand (ERE) decoder (Subsection 4.1) and the Filtered ERE decoder
(Subsection 4.2).

## Main declarations

* **Section 4.1 (ERE)**: `ereMaxExp`, `ereDecode`, `ereReduceLoopAux`, `ereReduceLoop`,
  `ereExpandLoop`, `finrank_inf_scaledSubspace_ge`, `finrank_reduceSubspace_le_scaledSubspace_ge`,
  `finrank_reduceSubspace_ambient_ge`, `finrank_reduceSubspace_ambient_bound_zero`,
  `expandSubspace_eq_scaledSubspace_of_le_of_ne_bot`, `ereDecode_eq_scaledSubspace`,
  `reduceSubspace_expandSubspace_ne_bot_of_mul_lt`,
  `ereDecode_eq_scaledSubspace_of_le_and_mul_lt`, `ere_ratio_lt_iff`,
  `ere_exists_reduction_length_iff`, `ere_exists_reduction_length_iff_nat`,
  `mul_le_sub_of_le_ereMaxExp`, `mul_le_sub_add_one_of_le_ereMaxExp`.
* **Section 4.2 (Filtered ERE)**: `expandSubspace_inf_scaledSubspace_ne_bot_iff`,
  `expandSubspace_inf_scaledSubspace_ne_bot_iff_mul_succ`, `filter_exponent_lt_iff_s_lt`,
  `filter_exponent_lt_iff_t_lt`, `filter_s_lt_iff_t_lt`, `filter_t_lt_at_one`, `filteredStep`,
  `filteredSeq`, `filteredSeq_mono`, `filteredSeq_eq_iSup`,
  `expandSubspace_inf_scaledSubspace_mono`, `expandSubspace_inf_scaledSubspace_le_scaledSubspace`,
  `filteredSeq_le_scaledSubspace`, `ereDecode_filteredSeq_eq_scaledSubspace`,
  `ereDecode_filteredSeq_eq_scaledSubspace_of_mul_lt`, `filteredEreMaxExp`,
  `succ_mul_le_sub_of_le_filteredEreMaxExp`, `succ_mul_le_sub_k_of_le_filteredEreMaxExp`,
  `div_add_eq_one_sub_div`, `div_add_ge_one_sub_div`, `div_add_gt_one_sub_div`,
  `bayes_filter_prob_ge`, `filter_prob_lt_iff_s_lt`.

## Source correspondence

* `Decoding.tex`:
  * Subsection 4.1 (`\label{sec: Improved techniques: Expand Reduce Expand and Filtered ERE}`,
    lines 586–648): Grassmann retention and ambient reduction (lines 590–595), Eq. (12)
    (`\label{eq:ERE_max_t}`, lines 598–607), Eq. (13') (`\label{eq:max_exp_ERE}`,
    lines 614–622), Algorithm 2 (`\label{alg:ExpandReduceExpand}`, lines 623–645).
  * Subsection 4.2 (`\label{subsec:filtered ERE}`, lines 649–745): intersection criterion
    (lines 652–657), Eq. (14) (`\label{eq:filter_cond}`, lines 660–668), filtered sequence
    (lines 670–676), Eq. (15) (`\label{eq:condition probability for filter}`, lines 680–690),
    Eq. (16) (`\label{eq:filter_ins_limit}`, lines 693–698), Algorithm 3
    (`\label{alg:FilteredERE}`, lines 723–744).

## Formalization Notes

* In Algorithm 3 (`Decoding.tex`, line 737, `arXiv:2607.16890v1`),
  the pseudocode writes $\mathcal{R}_2 := x_1 \mathcal{R}_2 + \cdots + x_{\mathrm{MaxExp}}
  \mathcal{R}_2$ before $\mathcal{R}_2$ is initialized; the surrounding text (lines 671–675)
  makes clear that the intended assignment is $\mathcal{R}_2 := x_1 \mathcal{R} + \cdots +
  x_{\mathrm{MaxExp}} \mathcal{R} = f_{\mathrm{exp}}(\mathcal{R}, x)$. Our formalization
  `filteredStep` and `filteredSeq` uses `expandSubspace F R x`.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Expand-Reduce-Expand (ERE) parameters and algorithms -/

section EreDefinitions

private def ereCeilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

private lemma ereCeilDiv_succ_sub_one {a b : ℕ} (hb : 0 < b) :
    ereCeilDiv (a + 1) b - 1 = a / b := by
  change (a + 1 + b - 1) / b - 1 = a / b
  rw [show a + 1 + b - 1 = a + b by omega, Nat.add_div_right a hb, Nat.add_sub_cancel]

/-- Maximum expansion count for the ERE decoder:
$\min\{\lceil (n - r + 1) / \dim(\mathcal{R}) \rceil - 1, k - 1\}$. -/
def ereMaxExp (n r k dimR : ℕ) : ℕ :=
  min (ereCeilDiv (n - r + 1) dimR - 1) (k - 1)

/-- Definitional expansion of `ereMaxExp`. -/
lemma ereMaxExp_def (n r k dimR : ℕ) :
    ereMaxExp n r k dimR = min ((n - r + 1 + dimR - 1) / dimR - 1) (k - 1) := by
  rfl

/-- When $\dim(\mathcal{R}) > 0$, `ereMaxExp` simplifies to
$\min\{\lfloor (n - r) / \dim(\mathcal{R}) \rfloor, k - 1\}$. -/
lemma ereMaxExp_eq_min_div {n r k dimR : ℕ} (hdimR : 0 < dimR) :
    ereMaxExp n r k dimR = min ((n - r) / dimR) (k - 1) := by
  rw [ereMaxExp, ereCeilDiv_succ_sub_one hdimR]

/-- Any expansion count $s \le \mathrm{ereMaxExp}$ satisfies $s \le k - 1$. -/
lemma le_sub_one_of_le_ereMaxExp {n r k dimR s : ℕ} (hs : s ≤ ereMaxExp n r k dimR) :
    s ≤ k - 1 :=
  hs.trans (min_le_right _ _)

/-- Any expansion count $s \le \mathrm{ereMaxExp}$ with $\dim(\mathcal{R}) > 0$ satisfies
$s \dim(\mathcal{R}) \le n - r$. -/
theorem mul_le_sub_of_le_ereMaxExp {n r k dimR s : ℕ} (hdimR : 0 < dimR)
    (hs : s ≤ ereMaxExp n r k dimR) :
    s * dimR ≤ n - r := by
  rw [ereMaxExp_eq_min_div hdimR] at hs
  exact (Nat.mul_le_mul_right dimR (hs.trans (min_le_left _ _))).trans
    (Nat.div_mul_le_self (n - r) dimR)

/-- Any expansion count $s \le \mathrm{ereMaxExp}$ with $\dim(\mathcal{R}) > 0$ satisfies
$s \dim(\mathcal{R}) \le n - r + 1$. -/
theorem mul_le_sub_add_one_of_le_ereMaxExp {n r k dimR s : ℕ} (hdimR : 0 < dimR)
    (hs : s ≤ ereMaxExp n r k dimR) :
    s * dimR ≤ n - r + 1 :=
  (mul_le_sub_of_le_ereMaxExp hdimR hs).trans (Nat.le_succ _)

variable {F E ι κ μ : Type*} [Field F] [Field E] [Algebra F E]

variable (F) in
/-- Three-stage Expand-Reduce-Expand (ERE) decoding map
$f_{\mathrm{exp}}(f_{\mathrm{red}}(f_{\mathrm{exp}}(R, x), y), z)$. -/
def ereDecode (R : Submodule F E) (x : ι → E) (y : κ → E) (z : μ → E) : Submodule F E :=
  expandSubspace F (reduceSubspace F (expandSubspace F R x) y) z

variable (F) in
/-- Definitional expansion of `ereDecode`. -/
lemma ereDecode_def (R : Submodule F E) (x : ι → E) (y : κ → E) (z : μ → E) :
    ereDecode F R x y z = expandSubspace F (reduceSubspace F (expandSubspace F R x) y) z := by
  rfl

/-- The ERE decoding map is monotone in the received subspace $R$. -/
lemma ereDecode_mono {R₁ R₂ : Submodule F E} (hR : R₁ ≤ R₂) (x : ι → E) (y : κ → E) (z : μ → E) :
    ereDecode F R₁ x y z ≤ ereDecode F R₂ x y z :=
  expandSubspace_mono (reduceSubspace_mono (expandSubspace_mono hR x) y) z

/-- Applying `ereDecode` to $\bot$ with a nonempty reduction family yields $\bot$. -/
@[simp, grind =] lemma ereDecode_bot [Nonempty κ] (x : ι → E) (y : κ → E) (z : μ → E) :
    ereDecode F (⊥ : Submodule F E) x y z = ⊥ := by
  simp [ereDecode_def]

section IterativeLoops

variable (F) in
/-- Auxiliary accumulator for the ERE reduction while-loop: iteratively intersects `cur` with
$z R_{\mathrm{exp}}$ for each multiplier $z$ in the list, stopping and returning the last
nonzero iterate immediately before reaching $\bot$. -/
noncomputable def ereReduceLoopAux (R_exp cur : Submodule F E) : List E → Submodule F E
  | [] => cur
  | z :: zs =>
    let next := cur ⊓ scaledSubspace F z R_exp
    @ite _ (next = ⊥) (Classical.propDecidable _) cur (ereReduceLoopAux R_exp next zs)

/-- Base case of `ereReduceLoopAux` on the empty list. -/
@[simp] lemma ereReduceLoopAux_nil (R_exp cur : Submodule F E) :
    ereReduceLoopAux F R_exp cur [] = cur := by rfl

/-- When the next intersection hits $\bot$, `ereReduceLoopAux` stops and returns `cur`. -/
lemma ereReduceLoopAux_cons_of_eq_bot {R_exp cur : Submodule F E} {z : E} {zs : List E}
    (h : cur ⊓ scaledSubspace F z R_exp = ⊥) :
    ereReduceLoopAux F R_exp cur (z :: zs) = cur := by
  change @ite _ (cur ⊓ scaledSubspace F z R_exp = ⊥) (Classical.propDecidable _) cur _ = cur
  exact ite_eq_left_iff.mpr fun hne ↦ absurd h hne

/-- When the next intersection stays nonzero, `ereReduceLoopAux` advances to it. -/
lemma ereReduceLoopAux_cons_of_ne_bot {R_exp cur : Submodule F E} {z : E} {zs : List E}
    (h : cur ⊓ scaledSubspace F z R_exp ≠ ⊥) :
    ereReduceLoopAux F R_exp cur (z :: zs) =
      ereReduceLoopAux F R_exp (cur ⊓ scaledSubspace F z R_exp) zs := by
  change @ite _ (cur ⊓ scaledSubspace F z R_exp = ⊥) (Classical.propDecidable _) cur _ = _
  exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h

/-- Every step of `ereReduceLoopAux` stays contained in the current accumulator. -/
lemma ereReduceLoopAux_le (R_exp cur : Submodule F E) (zs : List E) :
    ereReduceLoopAux F R_exp cur zs ≤ cur := by
  induction zs generalizing cur with
  | nil => exact le_rfl
  | cons z zs ih =>
    by_cases hnext : cur ⊓ scaledSubspace F z R_exp = ⊥
    · rw [ereReduceLoopAux_cons_of_eq_bot hnext]
    · rw [ereReduceLoopAux_cons_of_ne_bot hnext]
      exact (ih _).trans inf_le_left

/-- Starting from a nonzero subspace, `ereReduceLoopAux` never returns $\bot$. -/
lemma ereReduceLoopAux_ne_bot (R_exp cur : Submodule F E) (zs : List E) (hcur : cur ≠ ⊥) :
    ereReduceLoopAux F R_exp cur zs ≠ ⊥ := by
  induction zs generalizing cur with
  | nil => exact hcur
  | cons z zs ih =>
    by_cases hnext : cur ⊓ scaledSubspace F z R_exp = ⊥
    · rw [ereReduceLoopAux_cons_of_eq_bot hnext]
      exact hcur
    · rw [ereReduceLoopAux_cons_of_ne_bot hnext]
      exact ih _ hnext

/-- If intersecting `cur` with all multipliers in `zs` stays nonzero, `ereReduceLoopAux` equals
`cur ⊓ reduceSubspace F R_exp (fun i ↦ zs[i])`. -/
lemma ereReduceLoopAux_eq_inf_reduceSubspace (R_exp cur : Submodule F E) (zs : List E)
    (hne : cur ⊓ reduceSubspace F R_exp (fun i : Fin zs.length ↦ zs[i]) ≠ ⊥) :
    ereReduceLoopAux F R_exp cur zs =
      cur ⊓ reduceSubspace F R_exp (fun i : Fin zs.length ↦ zs[i]) := by
  induction zs generalizing cur with
  | nil =>
    have htop :
        reduceSubspace F R_exp (fun i : Fin ([] : List E).length ↦ ([] : List E)[i]) = ⊤ :=
      eq_top_iff.mpr fun _ _ ↦ mem_reduceSubspace_iff.mpr fun i ↦ absurd i.2 (by simp)
    rw [ereReduceLoopAux_nil, htop, inf_top_eq]
  | cons z zs ih =>
    have hsplit : reduceSubspace F R_exp (fun i : Fin (z :: zs).length ↦ (z :: zs)[i]) =
        scaledSubspace F z R_exp ⊓ reduceSubspace F R_exp (fun i : Fin zs.length ↦ zs[i]) := by
      simp only [reduceSubspace_def]
      refine le_antisymm
        (le_inf (iInf_le _ (0 : Fin (z :: zs).length)) (le_iInf fun j ↦ iInf_le _ j.succ))
        (le_iInf fun i ↦ i.cases inf_le_left fun j ↦ inf_le_right.trans (iInf_le _ j))
    rw [hsplit, ← inf_assoc] at hne ⊢
    have hnext : cur ⊓ scaledSubspace F z R_exp ≠ ⊥ := fun hbot ↦ by
      rw [hbot, bot_inf_eq] at hne; exact hne rfl
    rw [ereReduceLoopAux_cons_of_ne_bot hnext]
    exact ih _ hne

variable (F) in
/-- Iterative ERE reduction loop starting from `R_exp`, stopping one step before $\bot$. -/
noncomputable def ereReduceLoop (R_exp : Submodule F E) (zs : List E) : Submodule F E :=
  ereReduceLoopAux F R_exp R_exp zs

variable (F) in
/-- Definitional expansion of `ereReduceLoop`. -/
lemma ereReduceLoop_def (R_exp : Submodule F E) (zs : List E) :
    ereReduceLoop F R_exp zs = ereReduceLoopAux F R_exp R_exp zs := by rfl

/-- The output of `ereReduceLoop` is contained in `R_exp`. -/
lemma ereReduceLoop_le (R_exp : Submodule F E) (zs : List E) :
    ereReduceLoop F R_exp zs ≤ R_exp :=
  ereReduceLoopAux_le R_exp R_exp zs

/-- If `R_exp` is nonzero, `ereReduceLoop` produces a nonzero subspace. -/
lemma ereReduceLoop_ne_bot (R_exp : Submodule F E) (zs : List E) (hR : R_exp ≠ ⊥) :
    ereReduceLoop F R_exp zs ≠ ⊥ :=
  ereReduceLoopAux_ne_bot R_exp R_exp zs hR

/-- When `R_exp ⊓ reduceSubspace F R_exp (fun i ↦ zs[i]) ≠ ⊥`, `ereReduceLoop` equals that
intersection. -/
lemma ereReduceLoop_eq_inf_reduceSubspace (R_exp : Submodule F E) (zs : List E)
    (hne : R_exp ⊓ reduceSubspace F R_exp (fun i : Fin zs.length ↦ zs[i]) ≠ ⊥) :
    ereReduceLoop F R_exp zs =
      R_exp ⊓ reduceSubspace F R_exp (fun i : Fin zs.length ↦ zs[i]) :=
  ereReduceLoopAux_eq_inf_reduceSubspace R_exp R_exp zs hne

variable (F) in
/-- Iterative second-stage ERE expansion loop: while $\dim_F(\mathrm{Res}) < k$, replaces
$\mathrm{Res}$ by $\mathrm{Res} + x \mathrm{Res}$ for successive multipliers $x$. -/
noncomputable def ereExpandLoop (k : ℕ) (res : Submodule F E) : List E → Submodule F E
  | [] => res
  | x :: xs =>
    if Module.finrank F res < k then ereExpandLoop k (res ⊔ scaledSubspace F x res) xs else res

/-- Base case of `ereExpandLoop` on the empty list. -/
@[simp] lemma ereExpandLoop_nil (k : ℕ) (res : Submodule F E) :
    ereExpandLoop F k res [] = res := by rfl

/-- Recursive step of `ereExpandLoop`. -/
@[simp] lemma ereExpandLoop_cons (k : ℕ) (res : Submodule F E) (x : E) (xs : List E) :
    ereExpandLoop F k res (x :: xs) =
      if Module.finrank F res < k then ereExpandLoop F k (res ⊔ scaledSubspace F x res) xs
      else res := by rfl

/-- `ereExpandLoop` only enlarges its input subspace. -/
lemma le_ereExpandLoop (k : ℕ) (res : Submodule F E) (xs : List E) :
    res ≤ ereExpandLoop F k res xs := by
  induction xs generalizing res with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [ereExpandLoop_cons]
    split_ifs
    · exact le_sup_left.trans (ih _)
    · exact le_rfl

/-- Once $\dim_F(\mathrm{Res}) \ge k$, `ereExpandLoop` terminates immediately. -/
lemma ereExpandLoop_eq_of_ge {k : ℕ} {res : Submodule F E} (hge : k ≤ Module.finrank F res)
    (xs : List E) :
    ereExpandLoop F k res xs = res := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [not_lt.mpr hge]

/-- If `res` is contained in $a K$ and every multiplier lies in $K$, then `ereExpandLoop` stays
contained in $a K$. -/
lemma ereExpandLoop_le_scaledSubspace {K : IntermediateField F E} {a : E} (k : ℕ)
    {res : Submodule F E} (hres : res ≤ scaledSubspace F a K.toSubmodule) {xs : List E}
    (hxs : ∀ x ∈ xs, x ∈ K) :
    ereExpandLoop F k res xs ≤ scaledSubspace F a K.toSubmodule := by
  induction xs generalizing res with
  | nil => exact hres
  | cons x xs ih =>
    simp only [ereExpandLoop_cons]
    split_ifs
    · exact ih (sup_le hres (scaledSubspace_le_scaledSubspace_toSubmodule hres
        (hxs x (List.mem_cons_self ..)))) (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy))
    · exact hres

/-- If `res` lies in $a K$ ($a \neq 0$), all multipliers lie in $K$, and `ereExpandLoop` reaches
dimension at least $\dim_F K$, then it recovers the exact codeword $a K$. -/
theorem ereExpandLoop_eq_scaledSubspace_of_finrank_ge [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {res : Submodule F E}
    (hres : res ≤ scaledSubspace F a K.toSubmodule) {xs : List E} (hxs : ∀ x ∈ xs, x ∈ K)
    (hdim : Module.finrank F K ≤ Module.finrank F (ereExpandLoop F (Module.finrank F K) res xs)) :
    ereExpandLoop F (Module.finrank F K) res xs = scaledSubspace F a K.toSubmodule := by
  have hle := ereExpandLoop_le_scaledSubspace (Module.finrank F K) hres hxs
  have hle_dim : Module.finrank F (ereExpandLoop F (Module.finrank F K) res xs) ≤
      Module.finrank F K := by
    calc Module.finrank F (ereExpandLoop F (Module.finrank F K) res xs)
        ≤ Module.finrank F (scaledSubspace F a K.toSubmodule) := Submodule.finrank_mono hle
      _ = Module.finrank F K := finrank_scaledSubspace_toSubmodule ha
  exact Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_scaledSubspace_toSubmodule ha]; omega)

end IterativeLoops

end EreDefinitions

/-! ### 2. Grassmann retention, ambient reduction, and deterministic ERE recovery -/

section EreGrassmannAndRecovery

variable {F E ι κ μ : Type*} [Field F] [Field E] [Algebra F E]

/-- Two-term Grassmann retention inside a codeword $a K$ ($a \neq 0$): if $\hat{\mathcal{U}} \le
a K$ has dimension at least $k - \varepsilon$ and $x \in K^\times$, then
$\dim_F(\hat{\mathcal{U}} \cap x \hat{\mathcal{U}}) \ge k - 2 \varepsilon$. -/
theorem finrank_inf_scaledSubspace_ge [FiniteDimensional F E] {K : IntermediateField F E}
    {a : E} (ha : a ≠ 0) {Uhat : Submodule F E} (hUhat : Uhat ≤ scaledSubspace F a K.toSubmodule)
    {eps : ℕ} (hdim : Module.finrank F K - eps ≤ Module.finrank F Uhat) {x : E}
    (hxK : x ∈ K) (hx0 : x ≠ 0) :
    Module.finrank F K - 2 * eps ≤ Module.finrank F ↥(Uhat ⊓ scaledSubspace F x Uhat) := by
  have hsup_dim : Module.finrank F ↥(Uhat ⊔ scaledSubspace F x Uhat) ≤ Module.finrank F K := by
    calc Module.finrank F ↥(Uhat ⊔ scaledSubspace F x Uhat)
        ≤ Module.finrank F (scaledSubspace F a K.toSubmodule) :=
          Submodule.finrank_mono
            (sup_le hUhat (scaledSubspace_le_scaledSubspace_toSubmodule hUhat hxK))
      _ = Module.finrank F K := finrank_scaledSubspace_toSubmodule ha
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Uhat (scaledSubspace F x Uhat)
  rw [finrank_scaledSubspace hx0] at hgrass
  omega

/-- Iterated Grassmann retention inside a codeword $a K$ ($a \neq 0$): if $\hat{\mathcal{U}} \le
a K$ has dimension at least $k - \varepsilon$ and $y : \mathrm{Fin}\,m \to K^\times$, then
$\dim_F(f_{\mathrm{red}}(\hat{\mathcal{U}}, y)) \ge k - m \varepsilon$. -/
theorem finrank_reduceSubspace_le_scaledSubspace_ge [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {Uhat : Submodule F E}
    (hUhat : Uhat ≤ scaledSubspace F a K.toSubmodule) {eps m : ℕ}
    (hdim : Module.finrank F K - eps ≤ Module.finrank F Uhat) {y : Fin m → E}
    (hy : ∀ j, y j ∈ K ∧ y j ≠ 0) :
    Module.finrank F K - m * eps ≤ Module.finrank F (reduceSubspace F Uhat y) := by
  set V := scaledSubspace F a K.toSubmodule
  have hV_dim : Module.finrank F V = Module.finrank F K := finrank_scaledSubspace_toSubmodule ha
  let W : Fin m → Submodule F V := fun j ↦ (scaledSubspace F (y j) Uhat).comap V.subtype
  have hW_map : ∀ j, Submodule.map V.subtype (W j) = scaledSubspace F (y j) Uhat := fun j ↦ by
    rw [Submodule.map_comap_eq, Submodule.range_subtype,
      inf_eq_right.mpr (scaledSubspace_le_scaledSubspace_toSubmodule hUhat (hy j).1)]
  have hW_dim : ∀ j, Module.finrank F K - eps ≤ Module.finrank F (W j) := fun j ↦ by
    have heq := (Submodule.equivMapOfInjective V.subtype Subtype.val_injective (W j)).finrank_eq
    rw [heq, hW_map j, finrank_scaledSubspace (hy j).2]; exact hdim
  have hgrass := finrank_iInf_ge_sub_mul W hW_dim
  rw [hV_dim] at hgrass
  have hmap_le : Submodule.map V.subtype (⨅ j, W j) ≤ reduceSubspace F Uhat y := by
    rw [reduceSubspace_def]
    exact le_iInf fun j ↦ (Submodule.map_mono (iInf_le W j)).trans (hW_map j).le
  have hdim_iInf : Module.finrank F ↥(⨅ j, W j) ≤ Module.finrank F (reduceSubspace F Uhat y) := by
    rw [(Submodule.equivMapOfInjective V.subtype Subtype.val_injective (⨅ j, W j)).finrank_eq]
    exact Submodule.finrank_mono hmap_le
  have hsub : m * (Module.finrank F K - (Module.finrank F K - eps)) ≤ m * eps :=
    Nat.mul_le_mul_left m (by omega)
  omega

/-- Ambient Grassmann lower bound for subspace reduction: if $\dim_F W \ge n - c$ and every
multiplier $y_j$ is nonzero, then $\dim_F(f_{\mathrm{red}}(W, y)) \ge n - m c$. -/
theorem finrank_reduceSubspace_ambient_ge [FiniteDimensional F E] {W : Submodule F E} {c m : ℕ}
    (hW : Module.finrank F E - c ≤ Module.finrank F W) {y : Fin m → E} (hy : ∀ j, y j ≠ 0) :
    Module.finrank F E - m * c ≤ Module.finrank F (reduceSubspace F W y) := by
  have hdim : ∀ j : Fin m, Module.finrank F E - c ≤ Module.finrank F (scaledSubspace F (y j) W) :=
    fun j ↦ by rw [finrank_scaledSubspace (hy j)]; exact hW
  have hgrass := finrank_iInf_ge_sub_mul (fun j : Fin m ↦ scaledSubspace F (y j) W) hdim
  rw [← reduceSubspace_def] at hgrass
  have hsub : m * (Module.finrank F E - (Module.finrank F E - c)) ≤ m * c :=
    Nat.mul_le_mul_left m (by omega)
  omega

/-- At reduction length $m = \lceil n / c \rceil$ ($c > 0$), the ambient Grassmann lower bound
$n - m c$ drops to $0$. -/
lemma finrank_reduceSubspace_ambient_bound_zero {c : ℕ} (hc : 0 < c) :
    Module.finrank F E - ((Module.finrank F E + c - 1) / c) * c = 0 := by
  refine Nat.sub_eq_zero_of_le ?_
  have hdiv := Nat.div_add_mod (Module.finrank F E + c - 1) c
  have hmod := Nat.mod_lt (Module.finrank F E + c - 1) hc
  rw [mul_comm]
  omega

/-- Any nonzero $F$-subspace $W \le a K$ expands under a spanning family of $K / F$ to $a K$. -/
theorem expandSubspace_eq_scaledSubspace_of_le_of_ne_bot {K : IntermediateField F E} {a : E}
    {W : Submodule F E} (hW_ne : W ≠ ⊥) (hW_le : W ≤ scaledSubspace F a K.toSubmodule)
    {z : μ → E} (hz : Submodule.span F (Set.range z) = K.toSubmodule) :
    expandSubspace F W z = scaledSubspace F a K.toSubmodule := by
  rw [expandSubspace_eq_subfieldSpan W hz, scaledSubspace_toSubmodule_eq_span]
  congr 1
  refine le_antisymm ?_ ?_
  · rw [subfieldSpan_le_iff, ← scaledSubspace_toSubmodule_eq_span]
    exact hW_le
  · obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    rcases mem_scaledSubspace_iff.mp (hW_le hwW) with ⟨c, hcK, hcw⟩
    have hc0 : c ≠ 0 := fun h ↦ hw0 (by rw [h, mul_zero] at hcw; exact hcw.symm)
    have ha_mem : a ∈ subfieldSpan K W := by
      have hsmul : (⟨c⁻¹, K.inv_mem hcK⟩ : K) • w ∈ subfieldSpan K W :=
        Submodule.smul_mem _ _ (le_subfieldSpan K W hwW)
      have ha_eq : (⟨c⁻¹, K.inv_mem hcK⟩ : K) • w = a := by
        change c⁻¹ * w = a
        rw [← hcw, ← mul_assoc, mul_comm c⁻¹ a, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
      rwa [ha_eq] at hsmul
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem)

/-- Deterministic ERE recovery: whenever $f_{\mathrm{red}}(f_{\mathrm{exp}}(R, x), y)$ is nonzero
and contained in the codeword $a K$, expanding it by any spanning family $z$ of $K / F$ recovers
$a K$ exactly. -/
theorem ereDecode_eq_scaledSubspace {K : IntermediateField F E} {a : E} {R : Submodule F E}
    {x : ι → E} {y : κ → E} {z : μ → E}
    (hred_ne : reduceSubspace F (expandSubspace F R x) y ≠ ⊥)
    (hred_le : reduceSubspace F (expandSubspace F R x) y ≤ scaledSubspace F a K.toSubmodule)
    (hz : Submodule.span F (Set.range z) = K.toSubmodule) :
    ereDecode F R x y z = scaledSubspace F a K.toSubmodule :=
  expandSubspace_eq_scaledSubspace_of_le_of_ne_bot hred_ne hred_le hz

/-- Nontrivial survival guarantee for the codeword part: if $U \le a K$ ($a \neq 0$) expands to
dimension at least $k - \varepsilon$ and $m \varepsilon < k$, then reducing
$f_{\mathrm{exp}}(U, x)$ along $m$ nonzero elements of $K$ stays nonzero. -/
theorem reduceSubspace_expandSubspace_ne_bot_of_mul_lt [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {U : Submodule F E}
    (hU : U ≤ scaledSubspace F a K.toSubmodule) {x : ι → E} (hx : ∀ i, x i ∈ K)
    {eps m : ℕ} (hdim : Module.finrank F K - eps ≤ Module.finrank F (expandSubspace F U x))
    (hsurv : m * eps < Module.finrank F K) {y : Fin m → E} (hy : ∀ j, y j ∈ K ∧ y j ≠ 0) :
    reduceSubspace F (expandSubspace F U x) y ≠ ⊥ := by
  have hge := finrank_reduceSubspace_le_scaledSubspace_ge ha
    (expandSubspace_le_scaledSubspace_toSubmodule hU hx) hdim hy
  intro hbot; rw [hbot, finrank_bot] at hge; omega

/-- Combined ERE survival and exact recovery from $U \le R$ and $m \varepsilon < \dim_F K$. -/
theorem ereDecode_eq_scaledSubspace_of_le_and_mul_lt [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {U R : Submodule F E} (hUR : U ≤ R)
    (hU : U ≤ scaledSubspace F a K.toSubmodule) {x : ι → E} (hx : ∀ i, x i ∈ K)
    {eps m : ℕ} (hdim : Module.finrank F K - eps ≤ Module.finrank F (expandSubspace F U x))
    (hsurv : m * eps < Module.finrank F K) {y : Fin m → E} (hy : ∀ j, y j ∈ K ∧ y j ≠ 0)
    (hred_le : reduceSubspace F (expandSubspace F R x) y ≤ scaledSubspace F a K.toSubmodule)
    {z : μ → E} (hz : Submodule.span F (Set.range z) = K.toSubmodule) :
    ereDecode F R x y z = scaledSubspace F a K.toSubmodule := by
  have hU_ne := reduceSubspace_expandSubspace_ne_bot_of_mul_lt ha hU hx hdim hsurv hy
  have hR_ne : reduceSubspace F (expandSubspace F R x) y ≠ ⊥ := fun hbot ↦
    hU_ne (le_antisymm ((reduceSubspace_mono (expandSubspace_mono hUR x) y).trans hbot.le) bot_le)
  exact ereDecode_eq_scaledSubspace hR_ne hred_le hz

end EreGrassmannAndRecovery

/-! ### 3. ERE insertion-dimension threshold (Equation 12) -/

section EreThreshold

/-- Exact algebraic equivalence for the ERE reduction-window inequality: with $n = k r$,
$\dim(\mathcal{R}) = k - d + t$, $c = n - \dim(\mathcal{R}) s > 0$, and
$\varepsilon = k - (k - d) s > 0$, $n / c < k / \varepsilon$ holds if and only if
$t < (k - d)(r - 1)$. -/
theorem ere_ratio_lt_iff {k r s d t : ℕ} (hk : 0 < k) (hs : 0 < s) (hd : d ≤ k)
    (hc : (0 : ℚ) < ((k * r : ℕ) : ℚ) - ((k - d + t : ℕ) : ℚ) * (s : ℚ))
    (heps : (0 : ℚ) < (k : ℚ) - ((k - d : ℕ) : ℚ) * (s : ℚ)) :
    (((k * r : ℕ) : ℚ) / (((k * r : ℕ) : ℚ) - ((k - d + t : ℕ) : ℚ) * (s : ℚ)) <
        (k : ℚ) / ((k : ℚ) - ((k - d : ℕ) : ℚ) * (s : ℚ))) ↔
      (t : ℚ) < ((k : ℚ) - (d : ℚ)) * ((r : ℚ) - 1) := by
  have hksQ : (0 : ℚ) < (k : ℚ) * (s : ℚ) := mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hs)
  have hkd : ((k - d : ℕ) : ℚ) = (k : ℚ) - (d : ℚ) := Nat.cast_sub hd
  rw [div_lt_div_iff₀ hc heps, Nat.cast_mul, Nat.cast_add, hkd]
  have hdiff : (k : ℚ) * ((k : ℚ) * (r : ℚ) - ((k : ℚ) - (d : ℚ) + (t : ℚ)) * (s : ℚ)) -
      (k : ℚ) * (r : ℚ) * ((k : ℚ) - ((k : ℚ) - (d : ℚ)) * (s : ℚ)) =
      (k : ℚ) * (s : ℚ) * (((k : ℚ) - (d : ℚ)) * ((r : ℚ) - 1) - (t : ℚ)) := by ring
  constructor
  · intro hlt
    have hfac := pos_of_mul_pos_right (by linarith : (0 : ℚ) <
      (k : ℚ) * (s : ℚ) * (((k : ℚ) - (d : ℚ)) * ((r : ℚ) - 1) - (t : ℚ))) hksQ.le
    linarith
  · intro ht
    have hpos := mul_pos hksQ (by linarith : (0 : ℚ) <
      ((k : ℚ) - (d : ℚ)) * ((r : ℚ) - 1) - (t : ℚ))
    linarith

/-- Existence of a rational reduction length $m$ satisfying $n / c < m < k / \varepsilon$ is
equivalent to $t < (k - d)(r - 1)$. -/
theorem ere_exists_reduction_length_iff {k r s d t : ℕ} (hk : 0 < k) (hs : 0 < s) (hd : d ≤ k)
    (hc : (0 : ℚ) < ((k * r : ℕ) : ℚ) - ((k - d + t : ℕ) : ℚ) * (s : ℚ))
    (heps : (0 : ℚ) < (k : ℚ) - ((k - d : ℕ) : ℚ) * (s : ℚ)) :
    (∃ m : ℚ,
        ((k * r : ℕ) : ℚ) / (((k * r : ℕ) : ℚ) - ((k - d + t : ℕ) : ℚ) * (s : ℚ)) < m ∧
        m < (k : ℚ) / ((k : ℚ) - ((k - d : ℕ) : ℚ) * (s : ℚ))) ↔
      (t : ℚ) < ((k : ℚ) - (d : ℚ)) * ((r : ℚ) - 1) := by
  rw [← ere_ratio_lt_iff hk hs hd hc heps]
  set lhs : ℚ := ((k * r : ℕ) : ℚ) / (((k * r : ℕ) : ℚ) - ((k - d + t : ℕ) : ℚ) * (s : ℚ))
  set rhs : ℚ := (k : ℚ) / ((k : ℚ) - ((k - d : ℕ) : ℚ) * (s : ℚ))
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h1.trans h2, fun h ↦ ⟨(lhs + rhs) / 2, by linarith, by linarith⟩⟩

/-- Natural-number form of the ERE insertion-dimension threshold when $1 \le r$ and $d \le k$. -/
theorem ere_exists_reduction_length_iff_nat {k r s d t : ℕ} (hk : 0 < k) (hr : 1 ≤ r)
    (hs : 0 < s) (hd : d ≤ k)
    (hc : (0 : ℚ) < ((k * r : ℕ) : ℚ) - ((k - d + t : ℕ) : ℚ) * (s : ℚ))
    (heps : (0 : ℚ) < (k : ℚ) - ((k - d : ℕ) : ℚ) * (s : ℚ)) :
    (∃ m : ℚ,
        ((k * r : ℕ) : ℚ) / (((k * r : ℕ) : ℚ) - ((k - d + t : ℕ) : ℚ) * (s : ℚ)) < m ∧
        m < (k : ℚ) / ((k : ℚ) - ((k - d : ℕ) : ℚ) * (s : ℚ))) ↔
      t < (k - d) * (r - 1) := by
  rw [ere_exists_reduction_length_iff hk hs hd hc heps]
  have hcast : (((k - d) * (r - 1) : ℕ) : ℚ) = ((k : ℚ) - (d : ℚ)) * ((r : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_sub hr, Nat.cast_one]
  rw [← hcast, Nat.cast_lt]

end EreThreshold

/-! ### 4. Filtered ERE intersection criterion and parameter bounds -/

section FilteredIntersectionAndBounds

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Grassmann intersection criterion for filtering: for a finite-dimensional $F$-subspace
$R \le E$, $x : \mathrm{Fin}\,s \to E$, and $y \neq 0$, setting
$\mathcal{X} = \mathrm{span}_F(\mathrm{range}\,x)$ and $\mathcal{Y} = F \cdot y$, the intersection
$f_{\mathrm{exp}}(R, x) \cap y R$ is nontrivial if and only if
$\dim_F((\mathcal{X} + \mathcal{Y}) \cdot R) < \dim_F(f_{\mathrm{exp}}(R, x)) + \dim_F R$. -/
theorem expandSubspace_inf_scaledSubspace_ne_bot_iff {R : Submodule F E}
    [FiniteDimensional F R] {s : ℕ} (x : Fin s → E) {y : E} (hy : y ≠ 0) :
    (expandSubspace F R x ⊓ scaledSubspace F y R ≠ ⊥) ↔
      Module.finrank F (mulSubspace (Submodule.span F (Set.range x) ⊔ (F ∙ y)) R) <
        Module.finrank F (expandSubspace F R x) + Module.finrank F R := by
  have hmul : mulSubspace (Submodule.span F (Set.range x) ⊔ (F ∙ y)) R =
      expandSubspace F R x ⊔ scaledSubspace F y R := by
    rw [mulSubspace_sup_left, mulSubspace_comm (Submodule.span F (Set.range x)) R,
      ← expandSubspace_eq_mulSubspace_span, mulSubspace_span_singleton_left]
  rw [hmul]
  have hfin_scaled : ∀ c : E, FiniteDimensional F (scaledSubspace F c R) := fun c ↦ by
    rw [scaledSubspace_def]; exact Module.Finite.map R (LinearMap.mulLeft F c)
  have hfin_exp : FiniteDimensional F (expandSubspace F R x) := by
    rw [show expandSubspace F R x = Finset.univ.sup (fun i ↦ scaledSubspace F (x i) R) by
      rw [Finset.sup_univ_eq_iSup, expandSubspace_def]]
    classical
    refine Finset.induction_on (s := (Finset.univ : Finset (Fin s))) ?_ ?_
    · rw [Finset.sup_empty]; infer_instance
    · intro i t _ ht; rw [Finset.sup_insert]; exact Submodule.finite_sup _ _
  have hfin_y : FiniteDimensional F (scaledSubspace F y R) := hfin_scaled y
  have hfin_inf : FiniteDimensional F ↥(expandSubspace F R x ⊓ scaledSubspace F y R) :=
    Submodule.finiteDimensional_inf_right _ _
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (expandSubspace F R x) (scaledSubspace F y R)
  rw [finrank_scaledSubspace hy] at hgrass
  have hne_iff : (expandSubspace F R x ⊓ scaledSubspace F y R ≠ ⊥) ↔
      0 < Module.finrank F ↥(expandSubspace F R x ⊓ scaledSubspace F y R) := by
    rw [Nat.pos_iff_ne_zero]
    exact not_iff_not.mpr Submodule.finrank_eq_zero.symm
  rw [hne_iff]; omega

/-- Optimal-expansion specialization of the filtering intersection criterion: when
$\dim_F(f_{\mathrm{exp}}(R, x)) = s \dim_F R$, nontrivial intersection
$f_{\mathrm{exp}}(R, x) \cap y R \neq \bot$ is equivalent to
$\dim_F((\mathcal{X} + \mathcal{Y}) \cdot R) < (s + 1) \dim_F R$. -/
theorem expandSubspace_inf_scaledSubspace_ne_bot_iff_mul_succ {R : Submodule F E}
    [FiniteDimensional F R] {s : ℕ} (x : Fin s → E) {y : E} (hy : y ≠ 0)
    (hdim : Module.finrank F (expandSubspace F R x) = s * Module.finrank F R) :
    (expandSubspace F R x ⊓ scaledSubspace F y R ≠ ⊥) ↔
      Module.finrank F (mulSubspace (Submodule.span F (Set.range x) ⊔ (F ∙ y)) R) <
        (s + 1) * Module.finrank F R := by
  rw [expandSubspace_inf_scaledSubspace_ne_bot_iff x hy, hdim, Nat.succ_mul]

/-- Filtering exponent comparison: for $t > 0$,
$-n + (s + 1)(k - d + t) < -k + (s + 1)(k - d)$ is equivalent to $s < (n - k) / t - 1$. -/
theorem filter_exponent_lt_iff_s_lt {n k d t s : ℕ} (ht : 0 < t) :
    (-(n : ℚ) + ((s : ℚ) + 1) * ((k - d + t : ℕ) : ℚ) <
        -(k : ℚ) + ((s : ℚ) + 1) * ((k - d : ℕ) : ℚ)) ↔
      (s : ℚ) < ((n : ℚ) - (k : ℚ)) / (t : ℚ) - 1 := by
  have htQ : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
  rw [Nat.cast_add, mul_add]
  have h1 : (-(n : ℚ) + (((s : ℚ) + 1) * ((k - d : ℕ) : ℚ) + ((s : ℚ) + 1) * (t : ℚ)) <
      -(k : ℚ) + ((s : ℚ) + 1) * ((k - d : ℕ) : ℚ)) ↔
      ((s : ℚ) + 1) * (t : ℚ) < (n : ℚ) - (k : ℚ) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, ← lt_div_iff₀ htQ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Filtering exponent comparison rewritten as an insertion-dimension limit:
$-n + (s + 1)(k - d + t) < -k + (s + 1)(k - d)$ is equivalent to $t < (n - k) / (s + 1)$. -/
theorem filter_exponent_lt_iff_t_lt {n k d t s : ℕ} :
    (-(n : ℚ) + ((s : ℚ) + 1) * ((k - d + t : ℕ) : ℚ) <
        -(k : ℚ) + ((s : ℚ) + 1) * ((k - d : ℕ) : ℚ)) ↔
      (t : ℚ) < ((n : ℚ) - (k : ℚ)) / ((s : ℚ) + 1) := by
  have hs1 : (0 : ℚ) < (s : ℚ) + 1 := by positivity
  rw [Nat.cast_add, mul_add]
  have h1 : (-(n : ℚ) + (((s : ℚ) + 1) * ((k - d : ℕ) : ℚ) + ((s : ℚ) + 1) * (t : ℚ)) <
      -(k : ℚ) + ((s : ℚ) + 1) * ((k - d : ℕ) : ℚ)) ↔
      (t : ℚ) * ((s : ℚ) + 1) < (n : ℚ) - (k : ℚ) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, ← lt_div_iff₀ hs1]

/-- Equivalence between $s < (n - k) / t - 1$ and $t < (n - k) / (s + 1)$ for $t > 0$. -/
theorem filter_s_lt_iff_t_lt {n k t s : ℕ} (ht : 0 < t) :
    (s : ℚ) < ((n : ℚ) - (k : ℚ)) / (t : ℚ) - 1 ↔
      (t : ℚ) < ((n : ℚ) - (k : ℚ)) / ((s : ℚ) + 1) := by
  rw [← filter_exponent_lt_iff_s_lt (d := 0) ht, filter_exponent_lt_iff_t_lt]

/-- At the minimal expansion parameter $s = 1$, the filtering condition reduces to
$t < (n - k) / 2$. -/
theorem filter_t_lt_at_one {n k t : ℕ} (ht : 0 < t) :
    ((1 : ℕ) : ℚ) < ((n : ℚ) - (k : ℚ)) / (t : ℚ) - 1 ↔
      (t : ℚ) < ((n : ℚ) - (k : ℚ)) / 2 := by
  have h := filter_s_lt_iff_t_lt (n := n) (k := k) (t := t) (s := 1) ht
  rwa [show ((1 : ℕ) : ℚ) + 1 = (2 : ℚ) by norm_num] at h

end FilteredIntersectionAndBounds

/-! ### 5. Filtered update sequence, purity preservation, and Algorithm 3 parameters -/

section FilteredSequence

variable {F E ι κ μ : Type*} [Field F] [Field E] [Algebra F E]

variable (F) in
/-- Single filtering step $\mathcal{F}_{\mathrm{cur}} + (f_{\mathrm{exp}}(R, x) \cap y R)$. -/
def filteredStep (R F_cur : Submodule F E) (x : ι → E) (y : E) : Submodule F E :=
  F_cur ⊔ (expandSubspace F R x ⊓ scaledSubspace F y R)

variable (F) in
/-- Definitional expansion of `filteredStep`. -/
lemma filteredStep_def (R F_cur : Submodule F E) (x : ι → E) (y : E) :
    filteredStep F R F_cur x y = F_cur ⊔ (expandSubspace F R x ⊓ scaledSubspace F y R) := by rfl

/-- Each filtering step contains the previous accumulator subspace. -/
lemma le_filteredStep (R F_cur : Submodule F E) (x : ι → E) (y : E) :
    F_cur ≤ filteredStep F R F_cur x y := le_sup_left

/-- Each filtering step contains the newly extracted intersection
$f_{\mathrm{exp}}(R, x) \cap y R$. -/
lemma inf_le_filteredStep (R F_cur : Submodule F E) (x : ι → E) (y : E) :
    expandSubspace F R x ⊓ scaledSubspace F y R ≤ filteredStep F R F_cur x y := le_sup_right

/-- Lattice characterization of upper bounds on `filteredStep`. -/
lemma filteredStep_le_iff {R F_cur W : Submodule F E} {x : ι → E} {y : E} :
    filteredStep F R F_cur x y ≤ W ↔
      F_cur ≤ W ∧ expandSubspace F R x ⊓ scaledSubspace F y R ≤ W := sup_le_iff

variable (F) in
/-- Iterative filtered subspace sequence $\mathcal{F}^{(0)} = \bot$,
$\mathcal{F}^{(i + 1)} = \mathcal{F}^{(i)} + (f_{\mathrm{exp}}(R, x^{(i)}) \cap y^{(i)} R)$. -/
def filteredSeq (R : Submodule F E) (xs : ℕ → ι → E) (ys : ℕ → E) : ℕ → Submodule F E
  | 0 => ⊥
  | i + 1 => filteredStep F R (filteredSeq R xs ys i) (xs i) (ys i)

/-- The initial filtered subspace $\mathcal{F}^{(0)}$ is $\bot$. -/
@[simp, grind =] lemma filteredSeq_zero (R : Submodule F E) (xs : ℕ → ι → E) (ys : ℕ → E) :
    filteredSeq F R xs ys 0 = ⊥ := by rfl

/-- Successor recurrence for the filtered subspace sequence. -/
@[simp, grind =] lemma filteredSeq_succ (R : Submodule F E) (xs : ℕ → ι → E) (ys : ℕ → E)
    (i : ℕ) :
    filteredSeq F R xs ys (i + 1) =
      filteredStep F R (filteredSeq F R xs ys i) (xs i) (ys i) := by rfl

/-- One-step monotonicity of `filteredSeq`: $\mathcal{F}^{(i)} \le \mathcal{F}^{(i+1)}$. -/
lemma filteredSeq_le_succ (R : Submodule F E) (xs : ℕ → ι → E) (ys : ℕ → E) (i : ℕ) :
    filteredSeq F R xs ys i ≤ filteredSeq F R xs ys (i + 1) :=
  le_filteredStep R (filteredSeq F R xs ys i) (xs i) (ys i)

/-- Global monotonicity of the filtered sequence in the iteration index. -/
theorem filteredSeq_mono (R : Submodule F E) (xs : ℕ → ι → E) (ys : ℕ → E) :
    Monotone (filteredSeq F R xs ys) :=
  monotone_nat_of_le_succ (filteredSeq_le_succ R xs ys)

/-- The $m$-th filtered subspace equals the supremum of the first $m$ extracted intersections. -/
theorem filteredSeq_eq_iSup (R : Submodule F E) (xs : ℕ → ι → E) (ys : ℕ → E) (m : ℕ) :
    filteredSeq F R xs ys m =
      ⨆ i : Fin m, expandSubspace F R (xs i) ⊓ scaledSubspace F (ys i) R := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [filteredSeq_succ, filteredStep_def, ih]
    refine le_antisymm
      (sup_le (iSup_le fun i ↦ le_iSup
        (fun j : Fin (m + 1) ↦ expandSubspace F R (xs j) ⊓ scaledSubspace F (ys j) R) i.castSucc)
        (le_iSup (fun j : Fin (m + 1) ↦ expandSubspace F R (xs j) ⊓ scaledSubspace F (ys j) R)
          (Fin.last m)))
      (iSup_le fun j ↦ j.lastCases le_sup_right fun i ↦
        le_sup_of_le_left (le_iSup
          (fun k : Fin m ↦ expandSubspace F R (xs k) ⊓ scaledSubspace F (ys k) R) i))

/-- Monotonicity of extracted intersections in the subspace argument: if $U \le R$, then
$f_{\mathrm{exp}}(U, x) \cap y U \le f_{\mathrm{exp}}(R, x) \cap y R$. -/
lemma expandSubspace_inf_scaledSubspace_mono {U R : Submodule F E} (hUR : U ≤ R)
    (x : ι → E) (y : E) :
    expandSubspace F U x ⊓ scaledSubspace F y U ≤
      expandSubspace F R x ⊓ scaledSubspace F y R :=
  inf_le_inf (expandSubspace_mono hUR x) (scaledSubspace_mono y hUR)

/-- Codeword containment of codeword-part intersections: if $U \le a K$ and $y \in K$, then
$f_{\mathrm{exp}}(U, x) \cap y U \le a K$. -/
lemma expandSubspace_inf_scaledSubspace_le_scaledSubspace {K : IntermediateField F E} {a : E}
    {U : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) (x : ι → E) {y : E}
    (hy : y ∈ K) :
    expandSubspace F U x ⊓ scaledSubspace F y U ≤ scaledSubspace F a K.toSubmodule :=
  inf_le_right.trans (scaledSubspace_le_scaledSubspace_toSubmodule hU hy)

/-- Purity preservation: if every extracted intersection among the first $m$ filtering steps lies
in the codeword $a K$, then $\mathcal{F}^{(m)} \le a K$. -/
theorem filteredSeq_le_scaledSubspace {K : IntermediateField F E} {a : E} {R : Submodule F E}
    {xs : ℕ → ι → E} {ys : ℕ → E} {m : ℕ}
    (hpure : ∀ i < m,
      expandSubspace F R (xs i) ⊓ scaledSubspace F (ys i) R ≤ scaledSubspace F a K.toSubmodule) :
    filteredSeq F R xs ys m ≤ scaledSubspace F a K.toSubmodule := by
  rw [filteredSeq_eq_iSup]
  exact iSup_le fun i ↦ hpure i.1 i.2

/-- Second-stage ERE recovery from a pure filtered subspace $\mathcal{F}^{(m)}$. -/
theorem ereDecode_filteredSeq_eq_scaledSubspace [Nonempty κ] {K : IntermediateField F E} {a : E}
    {R : Submodule F E} {xs : ℕ → ι → E} {ys : ℕ → E} {m : ℕ}
    (hpure : ∀ i < m,
      expandSubspace F R (xs i) ⊓ scaledSubspace F (ys i) R ≤ scaledSubspace F a K.toSubmodule)
    {x' : ι → E} (hx' : ∀ i, x' i ∈ K) {y' : κ → E} (hy' : ∀ j, y' j ∈ K)
    (hred_ne : reduceSubspace F (expandSubspace F (filteredSeq F R xs ys m) x') y' ≠ ⊥)
    {z' : μ → E} (hz' : Submodule.span F (Set.range z') = K.toSubmodule) :
    ereDecode F (filteredSeq F R xs ys m) x' y' z' = scaledSubspace F a K.toSubmodule := by
  have hexp_le := expandSubspace_le_scaledSubspace_toSubmodule
    (filteredSeq_le_scaledSubspace hpure) hx'
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  exact ereDecode_eq_scaledSubspace hred_ne
    ((reduceSubspace_le _ y' j₀).trans
      (scaledSubspace_le_scaledSubspace_toSubmodule hexp_le (hy' j₀))) hz'

/-- Quantitative second-stage ERE recovery from a pure filtered subspace $\mathcal{F}^{(m)}$ under
the Grassmann survival condition $m' \varepsilon < \dim_F K$. -/
theorem ereDecode_filteredSeq_eq_scaledSubspace_of_mul_lt [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {R : Submodule F E}
    {xs : ℕ → ι → E} {ys : ℕ → E} {m : ℕ}
    (hpure : ∀ i < m,
      expandSubspace F R (xs i) ⊓ scaledSubspace F (ys i) R ≤ scaledSubspace F a K.toSubmodule)
    {x' : ι → E} (hx' : ∀ i, x' i ∈ K) {eps m' : ℕ} (hm' : 0 < m')
    (hdim : Module.finrank F K - eps ≤
      Module.finrank F (expandSubspace F (filteredSeq F R xs ys m) x'))
    (hsurv : m' * eps < Module.finrank F K) {y' : Fin m' → E} (hy' : ∀ j, y' j ∈ K ∧ y' j ≠ 0)
    {z' : μ → E} (hz' : Submodule.span F (Set.range z') = K.toSubmodule) :
    ereDecode F (filteredSeq F R xs ys m) x' y' z' = scaledSubspace F a K.toSubmodule := by
  have : Nonempty (Fin m') := Fin.pos_iff_nonempty.mp hm'
  exact ereDecode_filteredSeq_eq_scaledSubspace hpure hx' (fun j ↦ (hy' j).1)
    (reduceSubspace_expandSubspace_ne_bot_of_mul_lt ha (filteredSeq_le_scaledSubspace hpure)
      hx' hdim hsurv hy') hz'

/-- Maximum expansion count for Filtered ERE:
$\min\{\lceil (n - r + 1) / (\dim(\mathcal{R}) - 2) \rceil - 2,
\lfloor (n - k) / (\dim(\mathcal{R}) - 2) \rfloor - 1, k - 1\}$. -/
def filteredEreMaxExp (n r k dimR : ℕ) : ℕ :=
  min (min (ereCeilDiv (n - r + 1) (dimR - 2) - 2) ((n - k) / (dimR - 2) - 1)) (k - 1)

/-- Definitional expansion of `filteredEreMaxExp`. -/
lemma filteredEreMaxExp_def (n r k dimR : ℕ) :
    filteredEreMaxExp n r k dimR =
      min (min ((n - r + 1 + (dimR - 2) - 1) / (dimR - 2) - 2) ((n - k) / (dimR - 2) - 1))
        (k - 1) := by rfl

/-- The Filtered ERE expansion bound satisfies $\mathrm{filteredEreMaxExp} \le k - 1$. -/
lemma filteredEreMaxExp_le_sub_one (n r k dimR : ℕ) :
    filteredEreMaxExp n r k dimR ≤ k - 1 := min_le_right _ _

/-- For $\dim(\mathcal{R}) > 2$ and positive $s \le \mathrm{filteredEreMaxExp}$,
$(s + 1)(\dim(\mathcal{R}) - 2) \le n - r$. -/
theorem succ_mul_le_sub_of_le_filteredEreMaxExp {n r k dimR s : ℕ} (hdimR : 2 < dimR)
    (hs0 : 0 < s) (hs : s ≤ filteredEreMaxExp n r k dimR) :
    (s + 1) * (dimR - 2) ≤ n - r := by
  have h1 : s ≤ ereCeilDiv (n - r + 1) (dimR - 2) - 2 :=
    hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hceil := ereCeilDiv_succ_sub_one (a := n - r) (b := dimR - 2) (by omega)
  exact (Nat.mul_le_mul_right (dimR - 2) (by omega : s + 1 ≤ (n - r) / (dimR - 2))).trans
    (Nat.div_mul_le_self (n - r) (dimR - 2))

/-- For positive $s \le \mathrm{filteredEreMaxExp}$,
$(s + 1)(\dim(\mathcal{R}) - 2) \le n - k$. -/
theorem succ_mul_le_sub_k_of_le_filteredEreMaxExp {n r k dimR s : ℕ}
    (hs0 : 0 < s) (hs : s ≤ filteredEreMaxExp n r k dimR) :
    (s + 1) * (dimR - 2) ≤ n - k := by
  have h1 : s ≤ (n - k) / (dimR - 2) - 1 :=
    hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  exact (Nat.mul_le_mul_right (dimR - 2) (by omega : s + 1 ≤ (n - k) / (dimR - 2))).trans
    (Nat.div_mul_le_self (n - k) (dimR - 2))

end FilteredSequence

/-! ### 6. Bayes ratio lower bound for filtered elements (Equation 15) -/

section BayesRatioBound

/-- Exact complement identity $\frac{p_A}{p_A + p_B} = 1 - \frac{p_B}{p_A + p_B}$ for
$p_A > 0$ and $p_B \ge 0$. -/
lemma div_add_eq_one_sub_div {pA pB : ℚ} (hpA : 0 < pA) (hpB : 0 ≤ pB) :
    pA / (pA + pB) = 1 - pB / (pA + pB) := by
  have hpos : pA + pB ≠ 0 := by linarith
  field_simp; ring

/-- Elementary Bayes ratio lower bound: for $p_A > 0$ and $p_B \ge 0$,
$1 - \frac{p_B}{p_A} \le \frac{p_A}{p_A + p_B}$. -/
theorem div_add_ge_one_sub_div {pA pB : ℚ} (hpA : 0 < pA) (hpB : 0 ≤ pB) :
    1 - pB / pA ≤ pA / (pA + pB) := by
  have hsum : 0 < pA + pB := by linarith
  have hdiff : pA / (pA + pB) - (1 - pB / pA) = pB ^ 2 / (pA * (pA + pB)) := by field_simp; ring
  have hnn : 0 ≤ pB ^ 2 / (pA * (pA + pB)) := div_nonneg (sq_nonneg pB) (mul_pos hpA hsum).le
  linarith

/-- Strict Bayes ratio lower bound when $p_A > 0$ and $p_B > 0$:
$1 - \frac{p_B}{p_A} < \frac{p_A}{p_A + p_B}$. -/
theorem div_add_gt_one_sub_div {pA pB : ℚ} (hpA : 0 < pA) (hpB : 0 < pB) :
    1 - pB / pA < pA / (pA + pB) := by
  have hsum : 0 < pA + pB := by linarith
  have hdiff : pA / (pA + pB) - (1 - pB / pA) = pB ^ 2 / (pA * (pA + pB)) := by field_simp; ring
  have hpos : 0 < pB ^ 2 / (pA * (pA + pB)) := div_pos (sq_pos_of_pos hpB) (mul_pos hpA hsum)
  linarith

/-- Explicit $q$-power Bayes probability lower bound: for $q \ge 1$, setting
$p_A = q^{(k - d)(s + 1) - k}$ and $p_B = q^{(s + 1)(k - d + t) - n}$, we have
$1 - q^{(s + 1) t - (n - k)} \le \frac{p_A}{p_A + p_B}$. -/
theorem bayes_filter_prob_ge {q n k d t s : ℕ} (hq : 1 ≤ q) :
    let pA : ℚ := (q : ℚ) ^ (((k : ℤ) - (d : ℤ)) * ((s : ℤ) + 1) - (k : ℤ))
    let pB : ℚ := (q : ℚ) ^ (((s : ℤ) + 1) * ((k : ℤ) - (d : ℤ) + (t : ℤ)) - (n : ℤ))
    1 - (q : ℚ) ^ (((s : ℤ) + 1) * (t : ℤ) - ((n : ℤ) - (k : ℤ))) ≤ pA / (pA + pB) := by
  intro pA pB
  have hqpos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (by omega)
  have hratio : pB / pA = (q : ℚ) ^ (((s : ℤ) + 1) * (t : ℤ) - ((n : ℤ) - (k : ℤ))) := by
    dsimp only [pA, pB]; rw [← zpow_sub₀ hqpos.ne']; congr 1; ring
  rw [← hratio]
  exact div_add_ge_one_sub_div (zpow_pos hqpos _) (zpow_pos hqpos _).le

/-- For $q \ge 2$ and $t > 0$, the codeword-intersection probability estimate $p_A$ strictly
exceeds the ambient-intersection probability estimate $p_B$ if and only if
$s < (n - k) / t - 1$. -/
theorem filter_prob_lt_iff_s_lt {q n k d t s : ℕ} (hq : 2 ≤ q) (ht : 0 < t) :
    (q : ℚ) ^ (((s : ℤ) + 1) * ((k : ℤ) - (d : ℤ) + (t : ℤ)) - (n : ℤ)) <
        (q : ℚ) ^ (((k : ℤ) - (d : ℤ)) * ((s : ℤ) + 1) - (k : ℤ)) ↔
      (s : ℚ) < ((n : ℚ) - (k : ℚ)) / (t : ℚ) - 1 := by
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  have htQ : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
  rw [zpow_lt_zpow_iff_right₀ hq1]
  have hZ : (((s : ℤ) + 1) * ((k : ℤ) - (d : ℤ) + (t : ℤ)) - (n : ℤ) <
      ((k : ℤ) - (d : ℤ)) * ((s : ℤ) + 1) - (k : ℤ)) ↔
      ((s : ℤ) + 1) * (t : ℤ) < (n : ℤ) - (k : ℤ) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hZ]
  have hQ : (((s : ℤ) + 1) * (t : ℤ) < (n : ℤ) - (k : ℤ)) ↔
      ((s : ℚ) + 1) * (t : ℚ) < (n : ℚ) - (k : ℚ) := by exact_mod_cast Iff.rfl
  rw [hQ, ← lt_div_iff₀ htQ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end BayesRatioBound

end Papers.arxiv_2607_16890
