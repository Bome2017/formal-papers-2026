module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Papers.arxiv_2609_37375.Bures
public import Papers.arxiv_2609_37375.IteratedRegister

/-!
# Inductive Limit Pre-Hilbert Space and Incomplete Tensor Product Sectors

This module constructs the isometric inductive limit tower along a reference record sequence
$R_0$, the pre-Hilbert space `PreSector R₀`, and its Hilbert space completion
`IncompleteSector R₀` together with the universal extension operator `liftTowerCLM` for Section
4 of Andrew Lesniewski, *"Consistent histories and the ultrametric on
infinite tensor products of Hilbert spaces"* (`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `stepEmbed`, `towerEmbedAdd`, `towerEmbed`, `towerEmbed_succ`, `towerEmbed_comp`,
  `towerEmbed_iteratedVec`, `iteratedSiteOp_towerEmbed`: inductive tower of isometric embeddings
  between finite-register tensor product spaces along $R_0$.
* `preSectorSetoid`, `PreSector`, `preSectorMk`, `preEmbedIterated`: inductive limit pre-Hilbert
  space $\bigcup_{N \ge 0} \mathcal{H}_{\mathrm{reg}}^{\otimes N}$ along $R_0$.
* `IncompleteSector`, `embedIterated`, `dense_iUnion_range_embedIterated`,
  `dense_biUnion_range_embedIterated_ge`, `IncompleteSector.forall_of_closed_ge`,
  `IncompleteSector.clm_ext_of_ge`, `liftTowerCLM`, `norm_liftTowerCLM_le`: incomplete tensor
  product Hilbert space $\mathcal{H}_{R_0}$ and universal bounded linear extension out of the
  inductive tower.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter
open scoped Real NNReal ENNReal ComplexInnerProductSpace BigOperators Topology TensorProduct

universe u

section InductiveSector

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- One-step isometric embedding $\Psi \mapsto \Psi \otimes r_{0, N}$ along $R_0$. -/
noncomputable def stepEmbed (R₀ : RecordSeq H) (N : ℕ) :
    IteratedRegister H N →ₗᵢ[ℂ] IteratedRegister H (N + 1) :=
  iteratedExtendOne (R₀.norm_vec N) N

theorem stepEmbed_apply (R₀ : RecordSeq H) (N : ℕ) (Ψ : IteratedRegister H N) :
    stepEmbed R₀ N Ψ = Ψ ⊗ₜ[ℂ] R₀.vec N := by
  rw [stepEmbed, iteratedExtendOne_apply]

/-- Multi-step isometric embedding from level $M$ to level $M + k$ along $R_0$. -/
noncomputable def towerEmbedAdd (R₀ : RecordSeq H) (M k : ℕ) :
    IteratedRegister H M →ₗᵢ[ℂ] IteratedRegister H (M + k) :=
  Nat.rec (motive := fun n => IteratedRegister H M →ₗᵢ[ℂ] IteratedRegister H (M + n))
    LinearIsometry.id (fun n prev => (stepEmbed R₀ (M + n)).comp prev) k

private noncomputable def castRegister {M N : ℕ} (h : M = N) :
    IteratedRegister H M ≃ₗᵢ[ℂ] IteratedRegister H N :=
  h ▸ LinearIsometryEquiv.refl ℂ (IteratedRegister H M)

/-- Isometric transition map from `IteratedRegister H M` to `IteratedRegister H N` ($M \le N$)
appending $r_{0, M} \otimes \dots \otimes r_{0, N - 1}$. -/
noncomputable def towerEmbed (R₀ : RecordSeq H) {M N : ℕ} (h : M ≤ N) :
    IteratedRegister H M →ₗᵢ[ℂ] IteratedRegister H N :=
  (castRegister (Nat.add_sub_of_le h)).toLinearIsometry.comp (towerEmbedAdd R₀ M (N - M))

@[simp] theorem towerEmbed_refl (R₀ : RecordSeq H) (M : ℕ) :
    towerEmbed R₀ (le_refl M) = LinearIsometry.id := by
  have aux : ∀ (d : ℕ) (heq : M + d = M), d = 0 →
      (castRegister (H := H) heq).toLinearIsometry.comp (towerEmbedAdd R₀ M d) = .id := by
    rintro _ heq rfl; cases heq; rfl
  exact aux (M - M) (Nat.add_sub_of_le (le_refl M)) (Nat.sub_self M)

theorem towerEmbed_succ (R₀ : RecordSeq H) {M N : ℕ} (h : M ≤ N) :
    towerEmbed R₀ (Nat.le_succ_of_le h) = (stepEmbed R₀ N).comp (towerEmbed R₀ h) := by
  have aux : ∀ (k d : ℕ) (hk : M + k = N) (hd : M + d = N + 1), d = k + 1 →
      (castRegister (H := H) hd).toLinearIsometry.comp (towerEmbedAdd R₀ M d) =
        (stepEmbed R₀ N).comp
          ((castRegister (H := H) hk).toLinearIsometry.comp (towerEmbedAdd R₀ M k)) := by
    rintro k _ rfl hd rfl; cases hd; rfl
  exact aux (N - M) (N + 1 - M) (Nat.add_sub_of_le h)
    (Nat.add_sub_of_le (Nat.le_succ_of_le h)) (Nat.succ_sub h)

@[simp] theorem towerEmbed_succ_apply (R₀ : RecordSeq H) {M N : ℕ} (h : M ≤ N)
    (x : IteratedRegister H M) :
    towerEmbed R₀ (Nat.le_succ_of_le h) x = (towerEmbed R₀ h x) ⊗ₜ[ℂ] R₀.vec N :=
  (DFunLike.congr_fun (towerEmbed_succ R₀ h) x).trans (stepEmbed_apply R₀ N _)

theorem towerEmbed_comp (R₀ : RecordSeq H) {L M N : ℕ} (hLM : L ≤ M) (hMN : M ≤ N) :
    (towerEmbed R₀ hMN).comp (towerEmbed R₀ hLM) = towerEmbed R₀ (hLM.trans hMN) := by
  induction N with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hMN; rw [towerEmbed_refl]; rfl
  | succ N ih =>
    rcases eq_or_lt_of_le hMN with rfl | hlt
    · rw [towerEmbed_refl]; rfl
    · have hMN' : M ≤ N := Nat.lt_succ_iff.mp hlt
      rw [show towerEmbed R₀ hMN = (stepEmbed R₀ N).comp (towerEmbed R₀ hMN') from
          towerEmbed_succ R₀ hMN',
        show towerEmbed R₀ (hLM.trans hMN) =
          (stepEmbed R₀ N).comp (towerEmbed R₀ (hLM.trans hMN')) from
          towerEmbed_succ R₀ (hLM.trans hMN'),
        LinearIsometry.comp_assoc, ih hMN']

@[simp] theorem towerEmbed_comp_apply (R₀ : RecordSeq H) {L M N : ℕ} (hLM : L ≤ M) (hMN : M ≤ N)
    (x : IteratedRegister H L) :
    towerEmbed R₀ hMN (towerEmbed R₀ hLM x) = towerEmbed R₀ (hLM.trans hMN) x :=
  DFunLike.congr_fun (towerEmbed_comp R₀ hLM hMN) x

theorem norm_towerEmbed (R₀ : RecordSeq H) {M N : ℕ} (h : M ≤ N)
    (x : IteratedRegister H M) : ‖towerEmbed R₀ h x‖ = ‖x‖ := (towerEmbed R₀ h).norm_map x

theorem inner_towerEmbed (R₀ : RecordSeq H) {M N : ℕ} (h : M ≤ N)
    (x y : IteratedRegister H M) :
    ⟪towerEmbed R₀ h x, towerEmbed R₀ h y⟫ = ⟪x, y⟫ := (towerEmbed R₀ h).inner_map_map x y

/-- Action of `towerEmbed` on an $M$-step product vector. -/
theorem towerEmbed_iteratedVec (R₀ : RecordSeq H) (v : ℕ → H) {M N : ℕ} (h : M ≤ N) :
    towerEmbed R₀ h (iteratedVec v M) =
      iteratedVec (fun m => if m < M then v m else R₀.vec m) N := by
  induction N with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; simp
  | succ N ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [towerEmbed_refl, LinearIsometry.id_apply]
      exact iteratedVec_congr fun m hm => by simp [hm]
    · have hMN : M ≤ N := Nat.lt_succ_iff.mp hlt
      rw [show towerEmbed R₀ h (iteratedVec v M) =
          (towerEmbed R₀ hMN (iteratedVec v M)) ⊗ₜ[ℂ] R₀.vec N from
          towerEmbed_succ_apply R₀ hMN (iteratedVec v M),
        ih hMN, iteratedVec_succ]
      simp [not_lt.mpr hMN]

/-- Intertwining of `towerEmbed` with `iteratedSiteOp` once the site $m$ is strictly below $M$. -/
theorem iteratedSiteOp_towerEmbed (R₀ : RecordSeq H) {m M N : ℕ} (hm : m < M) (hMN : M ≤ N)
    (B : H →L[ℂ] H) (x : IteratedRegister H M) :
    iteratedSiteOp m B N (towerEmbed R₀ hMN x) =
      towerEmbed R₀ hMN (iteratedSiteOp m B M x) := by
  induction N with
  | zero => exact (Nat.not_lt_zero m (lt_of_lt_of_le hm hMN)).elim
  | succ N ih =>
    rcases eq_or_lt_of_le hMN with rfl | hlt
    · simp
    · have hMN' : M ≤ N := Nat.lt_succ_iff.mp hlt
      have hmN : m < N := lt_of_lt_of_le hm hMN'
      rw [show towerEmbed R₀ hMN x = (towerEmbed R₀ hMN' x) ⊗ₜ[ℂ] R₀.vec N from
          towerEmbed_succ_apply R₀ hMN' x,
        show towerEmbed R₀ hMN (iteratedSiteOp m B M x) =
          (towerEmbed R₀ hMN' (iteratedSiteOp m B M x)) ⊗ₜ[ℂ] R₀.vec N from
          towerEmbed_succ_apply R₀ hMN' (iteratedSiteOp m B M x),
        iteratedSiteOp_succ_of_lt hmN]
      change ((iteratedSiteOp m B N).rTensor H) (towerEmbed R₀ hMN' x ⊗ₜ[ℂ] R₀.vec N) = _
      rw [ContinuousLinearMap.rTensor_tmul, ih hMN']

/-- Equivalence relation on $\Sigma_N \mathcal{H}_{\mathrm{reg}}^{\otimes N}$ identifying pairs
that agree after isometric stabilization along $R_0$. -/
def preSectorSetoid (R₀ : RecordSeq H) : Setoid (Σ N : ℕ, IteratedRegister H N) where
  r a b := towerEmbed R₀ (le_max_left a.1 b.1) a.2 = towerEmbed R₀ (le_max_right a.1 b.1) b.2
  iseqv := by
    refine ⟨fun _ => rfl, fun {a b} h => ?_, fun {a b c} hab hbc => ?_⟩
    · have hMK : max a.1 b.1 ≤ max b.1 a.1 := max_le (le_max_right b.1 a.1) (le_max_left b.1 a.1)
      change towerEmbed R₀ (le_max_left b.1 a.1) b.2 = towerEmbed R₀ (le_max_right b.1 a.1) a.2
      rw [← towerEmbed_comp_apply R₀ (le_max_right a.1 b.1) hMK b.2,
        ← towerEmbed_comp_apply R₀ (le_max_left a.1 b.1) hMK a.2, h]
    · let K := max (max a.1 b.1) c.1
      have haK : a.1 ≤ K := (le_max_left a.1 b.1).trans (le_max_left _ c.1)
      have hbK : b.1 ≤ K := (le_max_right a.1 b.1).trans (le_max_left _ c.1)
      have hcK : c.1 ≤ K := le_max_right _ c.1
      have habK : towerEmbed R₀ haK a.2 = towerEmbed R₀ hbK b.2 := by
        rw [← towerEmbed_comp_apply R₀ (le_max_left a.1 b.1) (le_max_left _ c.1),
          ← towerEmbed_comp_apply R₀ (le_max_right a.1 b.1) (le_max_left _ c.1), hab]
      have hbcK : towerEmbed R₀ hbK b.2 = towerEmbed R₀ hcK c.2 := by
        rw [← towerEmbed_comp_apply R₀ (le_max_left b.1 c.1) (max_le hbK hcK),
          ← towerEmbed_comp_apply R₀ (le_max_right b.1 c.1) (max_le hbK hcK), hbc]
      apply (towerEmbed R₀ (max_le haK hcK)).injective
      rw [towerEmbed_comp_apply, towerEmbed_comp_apply]; exact habK.trans hbcK

private theorem preSectorRel_iff_forall {R₀ : RecordSeq H}
    (a b : Σ N : ℕ, IteratedRegister H N) :
    (preSectorSetoid R₀).r a b ↔
      ∀ K (ha : a.1 ≤ K) (hb : b.1 ≤ K), towerEmbed R₀ ha a.2 = towerEmbed R₀ hb b.2 := by
  refine ⟨fun h K ha hb => ?_, fun h => h (max a.1 b.1) (le_max_left _ _) (le_max_right _ _)⟩
  rw [← towerEmbed_comp_apply R₀ (le_max_left a.1 b.1) (max_le ha hb),
    ← towerEmbed_comp_apply R₀ (le_max_right a.1 b.1) (max_le ha hb), h]

private theorem preSectorRel_of_eq {R₀ : RecordSeq H} {a b : Σ N : ℕ, IteratedRegister H N}
    {K : ℕ} (ha : a.1 ≤ K) (hb : b.1 ≤ K) (h : towerEmbed R₀ ha a.2 = towerEmbed R₀ hb b.2) :
    (preSectorSetoid R₀).r a b := by
  apply (towerEmbed R₀ (max_le ha hb)).injective
  rw [towerEmbed_comp_apply, towerEmbed_comp_apply]; exact h

/-- Inductive pre-Hilbert space $\bigcup_{N \ge 0} \mathcal{H}_{\mathrm{reg}}^{\otimes N}$ along
$R_0$. -/
@[expose] def PreSector (R₀ : RecordSeq H) : Type u := Quotient (preSectorSetoid R₀)

/-- Canonical map sending an $N$-register tensor into `PreSector R₀`. -/
@[expose] def preSectorMk (R₀ : RecordSeq H) (N : ℕ) (x : IteratedRegister H N) : PreSector R₀ :=
  Quotient.mk (preSectorSetoid R₀) ⟨N, x⟩

theorem preSectorMk_towerEmbed (R₀ : RecordSeq H) {M N : ℕ} (h : M ≤ N)
    (x : IteratedRegister H M) :
    preSectorMk R₀ N (towerEmbed R₀ h x) = preSectorMk R₀ M x :=
  Quotient.sound (preSectorRel_of_eq (le_refl N) h (by simp))

private theorem exists_common_rep₂ (R₀ : RecordSeq H) (u v : PreSector R₀) :
    ∃ (N : ℕ) (x y : IteratedRegister H N),
      u = preSectorMk R₀ N x ∧ v = preSectorMk R₀ N y :=
  Quotient.inductionOn₂ u v fun a b =>
    ⟨max a.1 b.1, towerEmbed R₀ (le_max_left a.1 b.1) a.2,
      towerEmbed R₀ (le_max_right a.1 b.1) b.2,
      (preSectorMk_towerEmbed R₀ (le_max_left a.1 b.1) a.2).symm,
      (preSectorMk_towerEmbed R₀ (le_max_right a.1 b.1) b.2).symm⟩

private theorem exists_common_rep₃ (R₀ : RecordSeq H) (u v w : PreSector R₀) :
    ∃ (N : ℕ) (x y z : IteratedRegister H N),
      u = preSectorMk R₀ N x ∧ v = preSectorMk R₀ N y ∧ w = preSectorMk R₀ N z := by
  rcases exists_common_rep₂ R₀ u v with ⟨M, x₀, y₀, rfl, rfl⟩
  exact Quotient.inductionOn w fun c =>
    ⟨max M c.1, towerEmbed R₀ (le_max_left M c.1) x₀,
      towerEmbed R₀ (le_max_left M c.1) y₀, towerEmbed R₀ (le_max_right M c.1) c.2,
      (preSectorMk_towerEmbed R₀ (le_max_left M c.1) x₀).symm,
      (preSectorMk_towerEmbed R₀ (le_max_left M c.1) y₀).symm,
      (preSectorMk_towerEmbed R₀ (le_max_right M c.1) c.2).symm⟩

noncomputable instance instZeroPreSector (R₀ : RecordSeq H) : Zero (PreSector R₀) :=
  ⟨preSectorMk R₀ 0 0⟩

noncomputable instance instAddPreSector (R₀ : RecordSeq H) : Add (PreSector R₀) :=
  ⟨Quotient.lift₂
    (fun a b => preSectorMk R₀ (max a.1 b.1)
      (towerEmbed R₀ (le_max_left a.1 b.1) a.2 + towerEmbed R₀ (le_max_right a.1 b.1) b.2))
    fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound <| by
      let K := max (max a₁.1 b₁.1) (max a₂.1 b₂.1)
      refine preSectorRel_of_eq (le_max_left _ _) (le_max_right _ _) ?_
      rw [map_add, map_add, towerEmbed_comp_apply, towerEmbed_comp_apply,
        towerEmbed_comp_apply, towerEmbed_comp_apply,
        (preSectorRel_iff_forall a₁ a₂).mp ha K
          ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _)),
        (preSectorRel_iff_forall b₁ b₂).mp hb K
          ((le_max_right _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_right _ _))]⟩

noncomputable instance instNegPreSector (R₀ : RecordSeq H) : Neg (PreSector R₀) :=
  ⟨Quotient.lift (fun a => preSectorMk R₀ a.1 (-a.2)) fun a b hab => Quotient.sound <| by
    change towerEmbed R₀ _ (-a.2) = towerEmbed R₀ _ (-b.2); rw [map_neg, map_neg, hab]⟩

noncomputable instance instSubPreSector (R₀ : RecordSeq H) : Sub (PreSector R₀) :=
  ⟨fun u v => u + -v⟩

noncomputable instance instSMulPreSector (R₀ : RecordSeq H) : SMul ℂ (PreSector R₀) :=
  ⟨fun c => Quotient.lift (fun a => preSectorMk R₀ a.1 (c • a.2)) fun a b hab =>
    Quotient.sound <| by
      change towerEmbed R₀ _ (c • a.2) = towerEmbed R₀ _ (c • b.2); rw [map_smul, map_smul, hab]⟩

noncomputable instance instNormPreSector (R₀ : RecordSeq H) : Norm (PreSector R₀) :=
  ⟨Quotient.lift (fun a => ‖a.2‖) fun a b hab => by
    rw [← norm_towerEmbed R₀ (le_max_left a.1 b.1) a.2,
      ← norm_towerEmbed R₀ (le_max_right a.1 b.1) b.2, hab]⟩

noncomputable instance instDistPreSector (R₀ : RecordSeq H) : Dist (PreSector R₀) :=
  ⟨fun u v => ‖u - v‖⟩

noncomputable instance instInnerPreSector (R₀ : RecordSeq H) : Inner ℂ (PreSector R₀) :=
  ⟨Quotient.lift₂
    (fun a b => ⟪towerEmbed R₀ (le_max_left a.1 b.1) a.2,
      towerEmbed R₀ (le_max_right a.1 b.1) b.2⟫)
    fun a₁ b₁ a₂ b₂ ha hb => by
      let K := max (max a₁.1 b₁.1) (max a₂.1 b₂.1)
      rw [← inner_towerEmbed R₀ (le_max_left (max a₁.1 b₁.1) (max a₂.1 b₂.1)),
        ← inner_towerEmbed R₀ (le_max_right (max a₁.1 b₁.1) (max a₂.1 b₂.1)),
        towerEmbed_comp_apply, towerEmbed_comp_apply,
        towerEmbed_comp_apply, towerEmbed_comp_apply,
        (preSectorRel_iff_forall a₁ a₂).mp ha K
          ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _)),
        (preSectorRel_iff_forall b₁ b₂).mp hb K
          ((le_max_right _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_right _ _))]⟩

@[simp] theorem preSectorMk_zero (R₀ : RecordSeq H) (N : ℕ) :
    preSectorMk R₀ N 0 = (0 : PreSector R₀) := by
  change preSectorMk R₀ N 0 = preSectorMk R₀ 0 0
  rw [← preSectorMk_towerEmbed R₀ (Nat.zero_le N) 0, map_zero]

@[simp] theorem preSectorMk_add (R₀ : RecordSeq H) (N : ℕ) (x y : IteratedRegister H N) :
    preSectorMk R₀ N (x + y) = preSectorMk R₀ N x + preSectorMk R₀ N y := by
  symm
  change preSectorMk R₀ (max N N)
    (towerEmbed R₀ (le_max_left N N) x + towerEmbed R₀ (le_max_right N N) y) = _
  have aux : ∀ (M : ℕ) (hM : N ≤ M), M = N →
      preSectorMk R₀ M (towerEmbed R₀ hM x + towerEmbed R₀ hM y) = preSectorMk R₀ N (x + y) := by
    rintro _ hM rfl; simp
  exact aux (max N N) (le_max_left N N) (max_self N)

@[simp] theorem preSectorMk_neg (R₀ : RecordSeq H) (N : ℕ) (x : IteratedRegister H N) :
    preSectorMk R₀ N (-x) = -preSectorMk R₀ N x := rfl

@[simp] theorem preSectorMk_sub (R₀ : RecordSeq H) (N : ℕ) (x y : IteratedRegister H N) :
    preSectorMk R₀ N (x - y) = preSectorMk R₀ N x - preSectorMk R₀ N y := by
  rw [sub_eq_add_neg, preSectorMk_add, preSectorMk_neg]; rfl

@[simp] theorem preSectorMk_smul (R₀ : RecordSeq H) (c : ℂ) (N : ℕ) (x : IteratedRegister H N) :
    preSectorMk R₀ N (c • x) = c • preSectorMk R₀ N x := rfl

@[simp] theorem norm_preSectorMk (R₀ : RecordSeq H) (N : ℕ) (x : IteratedRegister H N) :
    ‖preSectorMk R₀ N x‖ = ‖x‖ := rfl

@[simp] theorem inner_preSectorMk (R₀ : RecordSeq H) (N : ℕ) (x y : IteratedRegister H N) :
    ⟪preSectorMk R₀ N x, preSectorMk R₀ N y⟫ = ⟪x, y⟫ := by
  change ⟪towerEmbed R₀ (le_max_left N N) x, towerEmbed R₀ (le_max_right N N) y⟫ = ⟪x, y⟫
  have aux : ∀ (M : ℕ) (hM : N ≤ M), M = N →
      ⟪towerEmbed R₀ hM x, towerEmbed R₀ hM y⟫ = ⟪x, y⟫ := by
    rintro _ hM rfl; exact inner_towerEmbed R₀ hM x y
  exact aux (max N N) (le_max_left N N) (max_self N)

noncomputable instance instAddCommGroupPreSector (R₀ : RecordSeq H) :
    AddCommGroup (PreSector R₀) where
  add_assoc u v w := by
    rcases exists_common_rep₃ R₀ u v w with ⟨N, x, y, z, rfl, rfl, rfl⟩
    simp only [← preSectorMk_add, add_assoc]
  zero_add := Quotient.ind fun a => by
    change (0 : PreSector R₀) + preSectorMk R₀ a.1 a.2 = preSectorMk R₀ a.1 a.2
    rw [← preSectorMk_zero R₀ a.1, ← preSectorMk_add, zero_add]
  add_zero := Quotient.ind fun a => by
    change preSectorMk R₀ a.1 a.2 + (0 : PreSector R₀) = preSectorMk R₀ a.1 a.2
    rw [← preSectorMk_zero R₀ a.1, ← preSectorMk_add, add_zero]
  neg_add_cancel := Quotient.ind fun a => by
    change -preSectorMk R₀ a.1 a.2 + preSectorMk R₀ a.1 a.2 = 0
    rw [← preSectorMk_neg, ← preSectorMk_add, neg_add_cancel, preSectorMk_zero]
  add_comm u v := by
    rcases exists_common_rep₂ R₀ u v with ⟨N, x, y, rfl, rfl⟩
    simp only [← preSectorMk_add, add_comm]
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance instNormedAddCommGroupPreSector (R₀ : RecordSeq H) :
    NormedAddCommGroup (PreSector R₀) where
  dist_self := Quotient.ind fun a => by
    change ‖preSectorMk R₀ a.1 a.2 - preSectorMk R₀ a.1 a.2‖ = 0
    rw [← preSectorMk_sub, sub_self, norm_preSectorMk, norm_zero]
  dist_comm u v := by
    rcases exists_common_rep₂ R₀ u v with ⟨N, x, y, rfl, rfl⟩
    change ‖preSectorMk R₀ N x - preSectorMk R₀ N y‖ = ‖preSectorMk R₀ N y - preSectorMk R₀ N x‖
    rw [← preSectorMk_sub, ← preSectorMk_sub, norm_preSectorMk, norm_preSectorMk]
    exact norm_sub_rev x y
  dist_triangle u v w := by
    rcases exists_common_rep₃ R₀ u v w with ⟨N, x, y, z, rfl, rfl, rfl⟩
    change ‖preSectorMk R₀ N x - preSectorMk R₀ N z‖ ≤
      ‖preSectorMk R₀ N x - preSectorMk R₀ N y‖ + ‖preSectorMk R₀ N y - preSectorMk R₀ N z‖
    simp only [← preSectorMk_sub, norm_preSectorMk]
    exact norm_sub_le_norm_sub_add_norm_sub x y z
  dist_eq u v := by
    rcases exists_common_rep₂ R₀ u v with ⟨N, x, y, rfl, rfl⟩
    change ‖preSectorMk R₀ N x - preSectorMk R₀ N y‖ = ‖-preSectorMk R₀ N x + preSectorMk R₀ N y‖
    rw [← sub_eq_neg_add, ← preSectorMk_sub, ← preSectorMk_sub, norm_preSectorMk, norm_preSectorMk]
    exact norm_sub_rev x y
  eq_of_dist_eq_zero {u v} h := by
    rcases exists_common_rep₂ R₀ u v with ⟨N, x, y, rfl, rfl⟩
    change ‖preSectorMk R₀ N x - preSectorMk R₀ N y‖ = 0 at h
    rw [← preSectorMk_sub, norm_preSectorMk] at h
    rw [sub_eq_zero.mp (norm_eq_zero.mp h)]

noncomputable instance instNormedSpacePreSector (R₀ : RecordSeq H) :
    NormedSpace ℂ (PreSector R₀) where
  one_smul := Quotient.ind fun a => by
    change (1 : ℂ) • preSectorMk R₀ a.1 a.2 = preSectorMk R₀ a.1 a.2
    rw [← preSectorMk_smul, one_smul]
  mul_smul c d := Quotient.ind fun a => by
    change (c * d) • preSectorMk R₀ a.1 a.2 = c • d • preSectorMk R₀ a.1 a.2
    simp only [← preSectorMk_smul, mul_smul]
  smul_zero c := by rw [← preSectorMk_zero R₀ 0, ← preSectorMk_smul, smul_zero]
  smul_add c u v := by
    rcases exists_common_rep₂ R₀ u v with ⟨N, x, y, rfl, rfl⟩
    simp only [← preSectorMk_add, ← preSectorMk_smul, smul_add]
  add_smul c d := Quotient.ind fun a => by
    change (c + d) • preSectorMk R₀ a.1 a.2 =
      c • preSectorMk R₀ a.1 a.2 + d • preSectorMk R₀ a.1 a.2
    rw [← preSectorMk_smul, ← preSectorMk_smul, ← preSectorMk_smul, ← preSectorMk_add, add_smul]
  zero_smul := Quotient.ind fun a => by
    change (0 : ℂ) • preSectorMk R₀ a.1 a.2 = 0
    rw [← preSectorMk_smul, zero_smul, preSectorMk_zero]
  norm_smul_le c := Quotient.ind fun a => by
    change ‖c • preSectorMk R₀ a.1 a.2‖ ≤ ‖c‖ * ‖preSectorMk R₀ a.1 a.2‖
    rw [← preSectorMk_smul, norm_preSectorMk, norm_preSectorMk, norm_smul]

noncomputable instance instInnerProductSpacePreSector (R₀ : RecordSeq H) :
    InnerProductSpace ℂ (PreSector R₀) where
  norm_sq_eq_re_inner := Quotient.ind fun a => by
    change ‖preSectorMk R₀ a.1 a.2‖ ^ 2 = RCLike.re ⟪preSectorMk R₀ a.1 a.2, preSectorMk R₀ a.1 a.2⟫
    rw [norm_preSectorMk, inner_preSectorMk]; exact norm_sq_eq_re_inner (𝕜 := ℂ) a.2
  conj_inner_symm u v := by
    rcases exists_common_rep₂ R₀ u v with ⟨N, x, y, rfl, rfl⟩
    rw [inner_preSectorMk, inner_preSectorMk, inner_conj_symm]
  add_left u v w := by
    rcases exists_common_rep₃ R₀ u v w with ⟨N, x, y, z, rfl, rfl, rfl⟩
    rw [← preSectorMk_add, inner_preSectorMk, inner_preSectorMk, inner_preSectorMk, inner_add_left]
  smul_left u v c := by
    rcases exists_common_rep₂ R₀ u v with ⟨N, x, y, rfl, rfl⟩
    rw [← preSectorMk_smul, inner_preSectorMk, inner_preSectorMk, inner_smul_left]

/-- Isometric embedding of `IteratedRegister H N` into `PreSector R₀`. -/
noncomputable def preEmbedIterated (R₀ : RecordSeq H) (N : ℕ) :
    IteratedRegister H N →ₗᵢ[ℂ] PreSector R₀ where
  toFun := preSectorMk R₀ N
  map_add' := preSectorMk_add R₀ N
  map_smul' c x := preSectorMk_smul R₀ c N x
  norm_map' := norm_preSectorMk R₀ N

/-- The incomplete tensor product Hilbert space along $R_0$, wrapping the metric completion of
`PreSector R₀` with diamond-free instances. -/
structure IncompleteSector (R₀ : RecordSeq H) : Type u where
  /-- Underlying element in `UniformSpace.Completion (PreSector R₀)`. -/
  raw : UniformSpace.Completion (PreSector R₀)

namespace IncompleteSector

variable {R₀ : RecordSeq H}

@[ext] theorem ext {x y : IncompleteSector R₀} (h : x.raw = y.raw) : x = y := by
  cases x; cases y; cases h; rfl

noncomputable instance : Zero (IncompleteSector R₀) := ⟨⟨0⟩⟩
noncomputable instance : Add (IncompleteSector R₀) := ⟨fun x y => ⟨x.raw + y.raw⟩⟩
noncomputable instance : Neg (IncompleteSector R₀) := ⟨fun x => ⟨-x.raw⟩⟩
noncomputable instance : Sub (IncompleteSector R₀) := ⟨fun x y => ⟨x.raw - y.raw⟩⟩
noncomputable instance : SMul ℂ (IncompleteSector R₀) := ⟨fun c x => ⟨c • x.raw⟩⟩
noncomputable instance : Norm (IncompleteSector R₀) := ⟨fun x => ‖x.raw‖⟩
noncomputable instance : Dist (IncompleteSector R₀) := ⟨fun x y => dist x.raw y.raw⟩
noncomputable instance : Inner ℂ (IncompleteSector R₀) :=
  ⟨fun x y => @inner ℂ (UniformSpace.Completion (PreSector R₀)) _ x.raw y.raw⟩

noncomputable instance : AddCommGroup (IncompleteSector R₀) where
  add_assoc x y z := ext (add_assoc x.raw y.raw z.raw)
  zero_add x := ext (zero_add x.raw)
  add_zero x := ext (add_zero x.raw)
  neg_add_cancel x := ext (neg_add_cancel x.raw)
  add_comm x y := ext (add_comm x.raw y.raw)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.raw y.raw)
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : NormedAddCommGroup (IncompleteSector R₀) where
  dist_self x := dist_self x.raw
  dist_comm x y := dist_comm x.raw y.raw
  dist_triangle x y z := dist_triangle x.raw y.raw z.raw
  dist_eq x y := by
    change dist x.raw y.raw = ‖-x.raw + y.raw‖; rw [dist_eq_norm, ← sub_eq_neg_add, norm_sub_rev]
  eq_of_dist_eq_zero h := ext (eq_of_dist_eq_zero h)

noncomputable instance : NormedSpace ℂ (IncompleteSector R₀) where
  one_smul x := ext (one_smul ℂ x.raw)
  mul_smul c d x := ext (mul_smul c d x.raw)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.raw y.raw)
  add_smul c d x := ext (add_smul c d x.raw)
  zero_smul x := ext (zero_smul ℂ x.raw)
  norm_smul_le c x := norm_smul_le c x.raw

noncomputable instance : InnerProductSpace ℂ (IncompleteSector R₀) where
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) x.raw
  conj_inner_symm x y := inner_conj_symm x.raw y.raw
  add_left x y z := inner_add_left x.raw y.raw z.raw
  smul_left x y c := inner_smul_left x.raw y.raw c

noncomputable instance : CompleteSpace (IncompleteSector R₀) :=
  Metric.complete_of_cauchySeq_tendsto fun s hs => by
    have hs' : CauchySeq (fun n => (s n).raw) := by rw [Metric.cauchySeq_iff] at hs ⊢; exact hs
    rcases cauchySeq_tendsto_of_complete hs' with ⟨z, hz⟩
    exact ⟨⟨z⟩, by rw [Metric.tendsto_atTop] at hz ⊢; exact hz⟩

/-- Canonical isometric embedding of `PreSector R₀` into `IncompleteSector R₀`. -/
noncomputable def ofPreSector (R₀ : RecordSeq H) : PreSector R₀ →ₗᵢ[ℂ] IncompleteSector R₀ where
  toFun u := ⟨u⟩
  map_add' u v := ext (UniformSpace.Completion.coe_add u v)
  map_smul' c u := ext (UniformSpace.Completion.coe_smul c u)
  norm_map' u := UniformSpace.Completion.norm_coe u

theorem denseRange_ofPreSector (R₀ : RecordSeq H) : DenseRange (ofPreSector R₀) := fun x =>
  Metric.mem_closure_range_iff.mpr fun ε hε =>
    let ⟨u, hu⟩ := (Metric.mem_closure_range_iff.mp
      (UniformSpace.Completion.denseRange_coe (α := PreSector R₀) x.raw)) ε hε
    ⟨u, hu⟩

end IncompleteSector

/-- Canonical isometric embedding of the $N$-register tensor space into `IncompleteSector R₀`. -/
noncomputable def embedIterated (R₀ : RecordSeq H) (N : ℕ) :
    IteratedRegister H N →ₗᵢ[ℂ] IncompleteSector R₀ :=
  (IncompleteSector.ofPreSector R₀).comp (preEmbedIterated R₀ N)

theorem embedIterated_apply_ofPreSector (R₀ : RecordSeq H) (N : ℕ) (x : IteratedRegister H N) :
    embedIterated R₀ N x = IncompleteSector.ofPreSector R₀ (preSectorMk R₀ N x) := by
  unfold embedIterated preEmbedIterated; rfl

theorem embedIterated_comp_towerEmbed (R₀ : RecordSeq H) {M N : ℕ} (h : M ≤ N) :
    (embedIterated R₀ N).comp (towerEmbed R₀ h) = embedIterated R₀ M := by
  ext x; simp [embedIterated_apply_ofPreSector, preSectorMk_towerEmbed]

@[simp] theorem embedIterated_towerEmbed_apply (R₀ : RecordSeq H) {M N : ℕ} (h : M ≤ N)
    (x : IteratedRegister H M) :
    embedIterated R₀ N (towerEmbed R₀ h x) = embedIterated R₀ M x :=
  DFunLike.congr_fun (embedIterated_comp_towerEmbed R₀ h) x

@[simp] theorem embedIterated_stepEmbed_apply (R₀ : RecordSeq H) (N : ℕ)
    (x : IteratedRegister H N) :
    embedIterated R₀ (N + 1) (x ⊗ₜ[ℂ] R₀.vec N) = embedIterated R₀ N x := by
  have h := embedIterated_towerEmbed_apply R₀ (Nat.le_succ_of_le (le_refl N)) x
  rwa [towerEmbed_succ_apply R₀ (le_refl N), towerEmbed_refl, LinearIsometry.id_apply] at h

theorem inner_embedIterated_of_le (R₀ : RecordSeq H) {M N : ℕ} (h : M ≤ N)
    (x : IteratedRegister H M) (y : IteratedRegister H N) :
    ⟪embedIterated R₀ M x, embedIterated R₀ N y⟫ = ⟪towerEmbed R₀ h x, y⟫ := by
  rw [← embedIterated_towerEmbed_apply R₀ h x, (embedIterated R₀ N).inner_map_map]

/-- The union of the finite-register subspaces `Set.range (embedIterated R₀ N)` is dense in
`IncompleteSector R₀`. -/
theorem dense_iUnion_range_embedIterated (R₀ : RecordSeq H) :
    Dense (⋃ N : ℕ, Set.range (embedIterated R₀ N)) := by
  have huniv : (⋃ N : ℕ, Set.range (embedIterated R₀ N)) =
      Set.range (IncompleteSector.ofPreSector R₀) := by
    ext w; simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨N, x, hx⟩ => ⟨preSectorMk R₀ N x, by rwa [← embedIterated_apply_ofPreSector]⟩,
      fun ⟨u, hu⟩ => Quotient.inductionOn u
        (fun a ha => ⟨a.1, a.2, by rwa [embedIterated_apply_ofPreSector]⟩) hu⟩
  rw [huniv]; exact IncompleteSector.denseRange_ofPreSector R₀

/-- The union of `Set.range (embedIterated R₀ N)` over $N \ge K$ is dense in `IncompleteSector R₀`
for any cutoff $K$. -/
theorem dense_biUnion_range_embedIterated_ge (R₀ : RecordSeq H) (K : ℕ) :
    Dense (⋃ (N : ℕ) (_ : K ≤ N), Set.range (embedIterated R₀ N)) := by
  have heq : (⋃ (N : ℕ) (_ : K ≤ N), Set.range (embedIterated R₀ N)) =
      ⋃ N : ℕ, Set.range (embedIterated R₀ N) := by
    ext w; simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨N, _, x, hx⟩ => ⟨N, x, hx⟩, fun ⟨N, x, hx⟩ =>
      ⟨max K N, le_max_left K N, towerEmbed R₀ (le_max_right K N) x,
        by rw [embedIterated_towerEmbed_apply, hx]⟩⟩
  rw [heq]; exact dense_iUnion_range_embedIterated R₀

theorem IncompleteSector.forall_of_closed_ge (R₀ : RecordSeq H) (K : ℕ)
    {P : IncompleteSector R₀ → Prop} (hcl : IsClosed {z | P z})
    (h : ∀ N ≥ K, ∀ x : IteratedRegister H N, P (embedIterated R₀ N x))
    (w : IncompleteSector R₀) : P w := by
  have hc := closure_minimal (s := ⋃ (N : ℕ) (_ : K ≤ N), Set.range (embedIterated R₀ N))
    (by intro z hz; simp only [Set.mem_iUnion, Set.mem_range] at hz
        rcases hz with ⟨N, hN, x, rfl⟩; exact h N hN x) hcl
  rw [(dense_biUnion_range_embedIterated_ge R₀ K).closure_eq] at hc; exact hc (Set.mem_univ w)

theorem IncompleteSector.clm_ext_of_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R₀ : RecordSeq H) (K : ℕ) {T₁ T₂ : IncompleteSector R₀ →L[ℂ] E}
    (h : ∀ N ≥ K, ∀ x : IteratedRegister H N,
      T₁ (embedIterated R₀ N x) = T₂ (embedIterated R₀ N x)) : T₁ = T₂ := by
  ext w
  exact IncompleteSector.forall_of_closed_ge R₀ K (isClosed_eq T₁.continuous T₂.continuous) h w

private theorem liftTower_compat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (R₀ : RecordSeq H) (f : ∀ N, IteratedRegister H N →L[ℂ] F)
    (hstep : ∀ N x, f (N + 1) (stepEmbed R₀ N x) = f N x)
    {M N : ℕ} (h : M ≤ N) (x : IteratedRegister H M) :
    f N (towerEmbed R₀ h x) = f M x := by
  induction N with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; simp
  | succ N ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hMN : M ≤ N := Nat.lt_succ_iff.mp hlt
      rw [show towerEmbed R₀ h x = stepEmbed R₀ N (towerEmbed R₀ hMN x) by
        rw [stepEmbed_apply]; exact towerEmbed_succ_apply R₀ hMN x, hstep N, ih hMN]

private noncomputable def preLiftTowerCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (R₀ : RecordSeq H) (f : ∀ N, IteratedRegister H N →L[ℂ] F)
    (C : ℝ) (hbound : ∀ N x, ‖f N x‖ ≤ C * ‖x‖)
    (hstep : ∀ N x, f (N + 1) (stepEmbed R₀ N x) = f N x) : PreSector R₀ →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := Quotient.lift (fun a => f a.1 a.2) fun a b hab => by
        rw [← liftTower_compat R₀ f hstep (le_max_left a.1 b.1) a.2,
          ← liftTower_compat R₀ f hstep (le_max_right a.1 b.1) b.2, hab]
      map_add' := fun u v => by
        rcases exists_common_rep₂ R₀ u v with ⟨N, x, y, rfl, rfl⟩
        rw [← preSectorMk_add]; exact (f N).map_add x y
      map_smul' := fun c u => Quotient.inductionOn u fun a => (f a.1).map_smul c a.2 }
    C (fun u => Quotient.inductionOn u fun a => hbound a.1 a.2)

/-- Universal property of `IncompleteSector R₀`: a step-compatible uniformly bounded family of
continuous linear maps out of `IteratedRegister H N` into a complete normed `ℂ`-space extends to
`IncompleteSector R₀`. -/
noncomputable def liftTowerCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (R₀ : RecordSeq H) (f : ∀ N, IteratedRegister H N →L[ℂ] F)
    (C : ℝ) (hbound : ∀ N x, ‖f N x‖ ≤ C * ‖x‖)
    (hstep : ∀ N x, f (N + 1) (stepEmbed R₀ N x) = f N x) : IncompleteSector R₀ →L[ℂ] F :=
  let g := (preLiftTowerCLM R₀ f C hbound hstep).extend
    (UniformSpace.Completion.toComplL (α := PreSector R₀) (S := ℂ))
  { toFun := fun x => g x.raw
    map_add' := fun x y => g.map_add x.raw y.raw
    map_smul' := fun c x => g.map_smul c x.raw
    cont := by
      rw [Metric.continuous_iff]; intro x ε hε
      rcases Metric.continuous_iff.mp g.continuous x.raw ε hε with ⟨δ, hδ, h⟩
      exact ⟨δ, hδ, fun y hy => h y.raw hy⟩ }

@[simp] theorem liftTowerCLM_embedIterated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (R₀ : RecordSeq H) (f : ∀ N, IteratedRegister H N →L[ℂ] F)
    (C : ℝ) (hbound : ∀ N x, ‖f N x‖ ≤ C * ‖x‖)
    (hstep : ∀ N x, f (N + 1) (stepEmbed R₀ N x) = f N x)
    (N : ℕ) (x : IteratedRegister H N) :
    liftTowerCLM R₀ f C hbound hstep (embedIterated R₀ N x) = f N x := by
  let e := UniformSpace.Completion.toComplL (α := PreSector R₀) (S := ℂ)
  have hd : DenseRange ⇑e := by
    rw [UniformSpace.Completion.coe_toComplL]; exact UniformSpace.Completion.denseRange_coe
  have hi : IsUniformInducing ⇑e := by
    rw [UniformSpace.Completion.coe_toComplL]
    exact UniformSpace.Completion.isUniformInducing_coe _
  change ((preLiftTowerCLM R₀ f C hbound hstep).extend e) (e (preSectorMk R₀ N x)) = f N x
  rw [ContinuousLinearMap.extend_eq _ hd hi]; rfl

theorem norm_liftTowerCLM_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (R₀ : RecordSeq H) (f : ∀ N, IteratedRegister H N →L[ℂ] F)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ N x, ‖f N x‖ ≤ C * ‖x‖)
    (hstep : ∀ N x, f (N + 1) (stepEmbed R₀ N x) = f N x) :
    ‖liftTowerCLM R₀ f C hbound hstep‖ ≤ C := by
  let T := liftTowerCLM R₀ f C hbound hstep
  refine ContinuousLinearMap.opNorm_le_bound T hC fun w =>
    IncompleteSector.forall_of_closed_ge R₀ 0
      (isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm))
      (fun N _ x => ?_) w
  change ‖T (embedIterated R₀ N x)‖ ≤ C * ‖embedIterated R₀ N x‖
  rw [liftTowerCLM_embedIterated, (embedIterated R₀ N).norm_map]; exact hbound N x

end InductiveSector
end Papers.arxiv_2609_37375
