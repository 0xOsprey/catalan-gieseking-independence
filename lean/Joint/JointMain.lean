module

public import OAI.NumberTheory.Transcendence.Joint.JointCocycle
public import OAI.NumberTheory.Transcendence.Catalan.Main
public import OAI.NumberTheory.Transcendence.Gieseking.Main
public import OAI.NumberTheory.Transcendence.Drive.Closure
public import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
public import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
public import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import OAI.NumberTheory.Transcendence.Fields.Core
import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Joint

open Complex IntermediateField Curves Analytic Series Matrix MvPolynomial

attribute [local instance] Curves.analyticCurve

local instance instCurveTopoJointMain : CurveTopo := CurveTopo.assembled
local instance instPerfectJointMain : Curves.Perfect := Perfect.assembled
local instance instFreeLineJointMain : FreeLine := FreeLine.assembled
local instance instProGaloisJointMain : ProGalois := ProGalois.assembled
local instance instDriveClosureJointMain : Drive.Closure := Drive.assemblyStepClosure

/-! ## Joint Drive vertex, readiness, continuity, and block matrix transport -/

abbrev V_joint : Drive.Vertex Gieseking.K0 (Word Bool 2 ⊕ Word Bool 2) :=
  (Catalan.V.baseChange hCat_le_Gies).sum Gieseking.V

theorem hReady_joint : V_joint.Ready False :=
  Drive.Vertex.Ready.sum (Catalan.hReady.baseChange hCat_le_Gies) Gieseking.hReady

lemma baseChange_gal_eq (g : GK Gieseking.K0) :
    (Catalan.V.baseChange hCat_le_Gies).gal g =
      Catalan.V.gal ⟨(g : GQ), ((qPart Catalan.K0).mem_fixingSubgroup_iff (g : GQ)).mpr fun x hx =>
        ((qPart Gieseking.K0).mem_fixingSubgroup_iff (g : GQ)).mp g.2 x (hCat_le_Gies hx)⟩ := by
  simp only [Drive.Vertex.baseChange_gal]
  congr 1

lemma hCont_Cat_baseChange : Continuous (Catalan.V.baseChange hCat_le_Gies).gal :=
  Drive.Vertex.continuous_gal_baseChange Catalan.hCont hCat_le_Gies

theorem hCont_joint : Continuous V_joint.gal := by
  change Continuous fun σ : GK Gieseking.K0 =>
    Groups.glSum ((Catalan.V.baseChange hCat_le_Gies).gal σ, Gieseking.V.gal σ)
  exact Groups.continuous_glSum.comp (hCont_Cat_baseChange.prodMk Gieseking.hCont)

lemma baseChange_gal_pow_mul (k₁ k₂ : ℕ) :
    (Catalan.V.baseChange hCat_le_Gies).gal (σ₁GK ^ k₁ * σ₂GK ^ k₂) =
      Catalan.V.gal (σ₁Cat ^ k₁ * σ₂Cat ^ k₂) := by
  rw [Drive.Vertex.baseChange_gal]
  have hsub : Subgroup.inclusion (GK_antitone hCat_le_Gies) (σ₁GK ^ k₁ * σ₂GK ^ k₂) =
      σ₁Cat ^ k₁ * σ₂Cat ^ k₂ := by
    apply Subtype.ext
    simp only [Subgroup.coe_inclusion, Subgroup.coe_mul, Subgroup.coe_pow]
    rfl
  rw [hsub]

def Gk_Cat (k₁ k₂ : ℕ) : GL (Word Bool 2) ℂ :=
  Matrix.GeneralLinearGroup.map (e3.comp (ZHat.proj Catalan.p3))
    (Catalan.V.gal (σ₁Cat ^ k₁ * σ₂Cat ^ k₂))

def Gk_Gies (k₁ k₂ : ℕ) : GL (Word Bool 2) ℂ :=
  Matrix.GeneralLinearGroup.map (e3.comp (ZHat.proj Catalan.p3))
    (Gieseking.V.gal (σ₁GK ^ k₁ * σ₂GK ^ k₂))

def Gk_joint (k₁ k₂ : ℕ) : GL (Word Bool 2 ⊕ Word Bool 2) ℂ :=
  Matrix.GeneralLinearGroup.map (e3.comp (ZHat.proj Catalan.p3))
    (V_joint.gal (σ₁GK ^ k₁ * σ₂GK ^ k₂))

lemma V_joint_P_eq :
    V_joint.P = Groups.glSum (Catalan.V.P, Gieseking.V.P) := by
  rw [Drive.Vertex.sum_P, Drive.Vertex.baseChange_P]

lemma V_joint_P_mul_Gk_eq (k₁ k₂ : ℕ) :
    V_joint.P * Gk_joint k₁ k₂ =
      Groups.glSum (Catalan.V.P * Gk_Cat k₁ k₂, Gieseking.V.P * Gk_Gies k₁ k₂) := by
  have hjoint : Gk_joint k₁ k₂ = Groups.glSum (Gk_Cat k₁ k₂, Gk_Gies k₁ k₂) := by
    change Matrix.GeneralLinearGroup.map (e3.comp (ZHat.proj Catalan.p3))
        (V_joint.gal (σ₁GK ^ k₁ * σ₂GK ^ k₂)) =
      Groups.glSum
        (Matrix.GeneralLinearGroup.map (e3.comp (ZHat.proj Catalan.p3))
           (Catalan.V.gal (σ₁Cat ^ k₁ * σ₂Cat ^ k₂)),
         Matrix.GeneralLinearGroup.map (e3.comp (ZHat.proj Catalan.p3))
           (Gieseking.V.gal (σ₁GK ^ k₁ * σ₂GK ^ k₂)))
    rw [Drive.Vertex.sum_gal, baseChange_gal_pow_mul, Groups.map_glSum]
  rw [V_joint_P_eq, hjoint, ← map_mul Groups.glSum]
  rfl

/-! ## Explicit `Gk_Cat` and `Gk_Gies` actions on `v0` -/

lemma Gk_Cat_mulVec_v0 (k₁ k₂ : ℕ) :
    (Gk_Cat k₁ k₂).val *ᵥ Catalan.v0 =
      Catalan.v0 + ((k₁ : ℂ) * e3 (c_Cat σ₁Cat) + (k₂ : ℂ) * e3 (c_Cat σ₂Cat)) •
        Catalan.C_comm_C.coeff := by
  have hgal := Catalan.bBasis.map_gal_proBetti 2 Catalan.xPt Catalan.yPt
    (ZHat.continuous_proj Catalan.p3) (σ₁Cat ^ k₁ * σ₂Cat ^ k₂) (.of Catalan.gammaPath)
  have hpow := proBetti_galK_Cat_pow_mul k₁ k₂
  let M : Matrix (Word Bool 2) (Word Bool 2) ℤ_[3] :=
    (Matrix.GeneralLinearGroup.map (ZHat.proj Catalan.p3)
      (Catalan.bBasis.gal 2 Catalan.xPt Catalan.yPt (σ₁Cat ^ k₁ * σ₂Cat ^ k₂))).val
  have hgal' : M *ᵥ (Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.of Catalan.gammaPath)).coeff =
      (Catalan.bBasis.proBetti ℤ_[3] 2
        ((ProPath.galK Catalan.xPt Catalan.yPt (σ₁Cat ^ k₁ * σ₂Cat ^ k₂))
          (ProPath.of Catalan.gammaPath))).coeff := hgal
  have hmap : (Gk_Cat k₁ k₂).val = M.map e3 := rfl
  funext w
  rw [hmap, Catalan.v0_eq_proBetti]
  have hmul : (M.map e3 *ᵥ
      (e3 ∘ (Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.of Catalan.gammaPath)).coeff)) w =
      e3 ((M *ᵥ (Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.of Catalan.gammaPath)).coeff) w) := by
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [hmul, hgal', hpow]
  have hadd : ((Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.of Catalan.gammaPath) +
      ((k₁ : ℤ_[3]) * c_Cat σ₁Cat + (k₂ : ℤ_[3]) * c_Cat σ₂Cat) • Catalan.C_comm).coeff w) =
      (Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.of Catalan.gammaPath)).coeff w +
      ((k₁ : ℤ_[3]) * c_Cat σ₁Cat + (k₂ : ℤ_[3]) * c_Cat σ₂Cat) * Catalan.C_comm.coeff w := by
    simp only [Series.coeff_eq, Series.add_apply, Series.smul_apply, smul_eq_mul]
  rw [hadd]
  simp only [map_add, map_mul, map_natCast]
  have hcC : e3 (Catalan.C_comm.coeff w) = Catalan.C_comm_C.coeff w := by
    have hc := congrArg (fun s : TWords ℂ Bool 2 => s.coeff w) Catalan.C_comm_C_eq_map
    simpa only [Series.coeff_eq, Series.map_apply] using hc.symm
  rw [hcC]
  simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]

lemma VP_Gk_Cat_mulVec_v0 (k₁ k₂ : ℕ) :
    (Catalan.V.P * Gk_Cat k₁ k₂).val *ᵥ Catalan.v0 =
      Catalan.V.P.val *ᵥ Catalan.v0 +
        ((k₁ : ℂ) * e3 (c_Cat σ₁Cat) + (k₂ : ℂ) * e3 (c_Cat σ₂Cat)) •
          (Catalan.V.P.val *ᵥ Catalan.C_comm_C.coeff) := by
  change (Catalan.V.P.val * (Gk_Cat k₁ k₂).val) *ᵥ Catalan.v0 = _
  rw [← Matrix.mulVec_mulVec, Gk_Cat_mulVec_v0 k₁ k₂, Matrix.mulVec_add, Matrix.mulVec_smul]

lemma Gk_Gies_mulVec_v0 (k₁ k₂ : ℕ) :
    (Gk_Gies k₁ k₂).val *ᵥ Gieseking.v0 =
      Gieseking.v0 + ((k₁ : ℂ) * e3 (c_Gies σ₁GK) + (k₂ : ℂ) * e3 (c_Gies σ₂GK)) •
        Gieseking.C_comm_C.coeff := by
  have hgal := Gieseking.bBasis.map_gal_proBetti 2 Gieseking.xPt Gieseking.yPt
    (ZHat.continuous_proj Catalan.p3) (σ₁GK ^ k₁ * σ₂GK ^ k₂) (.of Gieseking.gammaPath)
  have hpow := proBetti_galK_Gies_pow_mul k₁ k₂
  let M : Matrix (Word Bool 2) (Word Bool 2) ℤ_[3] :=
    (Matrix.GeneralLinearGroup.map (ZHat.proj Catalan.p3)
      (Gieseking.bBasis.gal 2 Gieseking.xPt Gieseking.yPt (σ₁GK ^ k₁ * σ₂GK ^ k₂))).val
  have hgal' : M *ᵥ (Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.of Gieseking.gammaPath)).coeff =
      (Gieseking.bBasis.proBetti ℤ_[3] 2
        ((ProPath.galK Gieseking.xPt Gieseking.yPt (σ₁GK ^ k₁ * σ₂GK ^ k₂))
          (ProPath.of Gieseking.gammaPath))).coeff := hgal
  have hmap : (Gk_Gies k₁ k₂).val = M.map e3 := rfl
  funext w
  rw [hmap, Gieseking.v0_eq_proBetti]
  have hmul : (M.map e3 *ᵥ
      (e3 ∘ (Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.of Gieseking.gammaPath)).coeff)) w =
      e3 ((M *ᵥ (Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.of Gieseking.gammaPath)).coeff) w) := by
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [hmul, hgal', hpow]
  have hadd : ((Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.of Gieseking.gammaPath) +
      ((k₁ : ℤ_[3]) * c_Gies σ₁GK + (k₂ : ℤ_[3]) * c_Gies σ₂GK) • Gieseking.C_comm).coeff w) =
      (Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.of Gieseking.gammaPath)).coeff w +
      ((k₁ : ℤ_[3]) * c_Gies σ₁GK + (k₂ : ℤ_[3]) * c_Gies σ₂GK) * Gieseking.C_comm.coeff w := by
    simp only [Series.coeff_eq, Series.add_apply, Series.smul_apply, smul_eq_mul]
  rw [hadd]
  simp only [map_add, map_mul, map_natCast]
  have hcC : e3 (Gieseking.C_comm.coeff w) = Gieseking.C_comm_C.coeff w := by
    have hc := congrArg (fun s : TWords ℂ Bool 2 => s.coeff w) Gieseking.C_comm_C_eq_map
    simpa only [Series.coeff_eq, Series.map_apply] using hc.symm
  rw [hcC]
  simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]

lemma VP_Gk_Gies_mulVec_v0 (k₁ k₂ : ℕ) :
    (Gieseking.V.P * Gk_Gies k₁ k₂).val *ᵥ Gieseking.v0 =
      Gieseking.V.P.val *ᵥ Gieseking.v0 +
        ((k₁ : ℂ) * e3 (c_Gies σ₁GK) + (k₂ : ℂ) * e3 (c_Gies σ₂GK)) •
          (Gieseking.V.P.val *ᵥ Gieseking.C_comm_C.coeff) := by
  change (Gieseking.V.P.val * (Gk_Gies k₁ k₂).val) *ᵥ Gieseking.v0 = _
  rw [← Matrix.mulVec_mulVec, Gk_Gies_mulVec_v0 k₁ k₂, Matrix.mulVec_add, Matrix.mulVec_smul]

def lam_Cat₁ : ℂ := -4 * I * e3 (c_Cat σ₁Cat) * (Real.pi : ℂ) ^ 2
def lam_Cat₂ : ℂ := -4 * I * e3 (c_Cat σ₂Cat) * (Real.pi : ℂ) ^ 2
def lam_Gies₁ : ℂ := -4 * I * e3 (c_Gies σ₁GK) * (Real.pi : ℂ) ^ 2
def lam_Gies₂ : ℂ := -4 * I * e3 (c_Gies σ₂GK) * (Real.pi : ℂ) ^ 2

def det_lam : ℂ := lam_Cat₁ * lam_Gies₂ - lam_Cat₂ * lam_Gies₁

lemma det_lam_ne_zero : det_lam ≠ 0 := by
  have hfac : det_lam =
      (-4 * I * (Real.pi : ℂ) ^ 2) ^ 2 *
        (e3 (c_Cat σ₁Cat) * e3 (c_Gies σ₂GK) - e3 (c_Cat σ₂Cat) * e3 (c_Gies σ₁GK)) := by
    dsimp [det_lam, lam_Cat₁, lam_Cat₂, lam_Gies₁, lam_Gies₂]
    ring
  rw [hfac]
  refine mul_ne_zero (pow_ne_zero 2 ?_) det_e3_ne_zero
  simp [Complex.I_ne_zero, Real.pi_ne_zero]

lemma aeval_Cat_P_pi_Gk (k₁ k₂ : ℕ) :
    MvPolynomial.aeval (fun i => (Catalan.V.P * Gk_Cat k₁ k₂).val i.1 i.2) Catalan.P_pi =
      (Real.pi : ℂ) := by
  simp only [Catalan.P_pi, map_mul, aeval_C, Catalan.aeval_linForm, VP_Gk_Cat_mulVec_v0,
    Pi.add_apply, Pi.smul_apply, Catalan.VP_mulVec_C_comm_wFalse, smul_zero, add_zero,
    Catalan.VP_v0_wFalse]
  change 2 * I * (-(Real.pi * I / 2)) = (Real.pi : ℂ)
  calc 2 * I * (-(Real.pi * I / 2)) = -(Real.pi : ℂ) * I ^ 2 := by ring
    _ = (Real.pi : ℂ) := by rw [Complex.I_sq]; ring

lemma aeval_Cat_P_log2_Gk (k₁ k₂ : ℕ) :
    MvPolynomial.aeval (fun i => (Catalan.V.P * Gk_Cat k₁ k₂).val i.1 i.2) Catalan.P_log2 =
      (Real.log 2 : ℂ) := by
  simp only [Catalan.P_log2, map_sub, map_mul, map_ofNat, Catalan.aeval_linForm, VP_Gk_Cat_mulVec_v0,
    Pi.add_apply, Pi.smul_apply, Catalan.VP_mulVec_C_comm_wFalse, Catalan.VP_mulVec_C_comm_wTrue,
    smul_zero, add_zero, Catalan.VP_v0_wFalse, Catalan.VP_v0_wTrue]
  push_cast
  ring

lemma aeval_Cat_P_G_Gk (k₁ k₂ : ℕ) :
    MvPolynomial.aeval (fun i => (Catalan.V.P * Gk_Cat k₁ k₂).val i.1 i.2) Catalan.P_G =
      (Catalan.catalanConstant : ℂ) + (k₁ : ℂ) * lam_Cat₁ + (k₂ : ℂ) * lam_Cat₂ := by
  simp only [Catalan.P_G, map_mul, map_add, map_sub, map_pow, aeval_C, aeval_Cat_P_pi_Gk,
    aeval_Cat_P_log2_Gk, Catalan.aeval_linForm, VP_Gk_Cat_mulVec_v0, Pi.add_apply, Pi.smul_apply,
    Catalan.VP_mulVec_C_comm_wFT, smul_eq_mul, Catalan.VP_v0_wFT]
  have hi : algebraMap Catalan.K0 ℂ Catalan.iK0 = I := rfl
  have h16 : algebraMap Catalan.K0 ℂ (1 / 16 : Catalan.K0) = (1 / 16 : ℂ) := by
    simp only [map_div₀, map_one, map_ofNat]
  have hi2 : algebraMap Catalan.K0 ℂ (Catalan.iK0 / 2) = I / 2 := by
    rw [map_div₀, map_ofNat, hi]
  rw [hi, h16, hi2]
  calc I * (-((Real.pi ^ 2 / 16 : ℝ) : ℂ) + I * Real.pi / 2 * Real.log 2 -
        I * Catalan.catalanConstant +
        ((k₁ : ℂ) * e3 (c_Cat σ₁Cat) + (k₂ : ℂ) * e3 (c_Cat σ₂Cat)) * (-4 * (Real.pi : ℂ) ^ 2) +
        1 / 16 * (Real.pi : ℂ) ^ 2 - I / 2 * (Real.pi : ℂ) * Real.log 2)
      = -I ^ 2 * (Catalan.catalanConstant : ℂ) +
        (k₁ : ℂ) * (-4 * I * e3 (c_Cat σ₁Cat) * (Real.pi : ℂ) ^ 2) +
        (k₂ : ℂ) * (-4 * I * e3 (c_Cat σ₂Cat) * (Real.pi : ℂ) ^ 2) := by
          push_cast; ring
    _ = (Catalan.catalanConstant : ℂ) + (k₁ : ℂ) * lam_Cat₁ + (k₂ : ℂ) * lam_Cat₂ := by
          rw [Complex.I_sq]; dsimp [lam_Cat₁, lam_Cat₂]; ring

lemma aeval_Gies_P_pi_Gk (k₁ k₂ : ℕ) :
    MvPolynomial.aeval (fun i => (Gieseking.V.P * Gk_Gies k₁ k₂).val i.1 i.2) Gieseking.P_pi =
      (Real.pi : ℂ) := by
  simp only [Gieseking.P_pi, map_mul, aeval_C, Gieseking.aeval_linForm, VP_Gk_Gies_mulVec_v0,
    Pi.add_apply, Pi.smul_apply, Gieseking.VP_mulVec_C_comm_wFalse, smul_zero, add_zero,
    Gieseking.VP_v0_wFalse]
  have hi : algebraMap Gieseking.K0 ℂ Gieseking.iK0 = I := rfl
  have h3i2 : algebraMap Gieseking.K0 ℂ (3 * Gieseking.iK0 / 2) = 3 * I / 2 := by
    simp only [map_div₀, map_mul, map_ofNat, hi]
  rw [h3i2]
  calc (3 * I / 2) * (-(2 * Real.pi * I / 3)) = -(Real.pi : ℂ) * I ^ 2 := by ring
    _ = (Real.pi : ℂ) := by rw [Complex.I_sq]; ring

lemma aeval_Gies_P_log2_Gk (k₁ k₂ : ℕ) :
    MvPolynomial.aeval (fun i => (Gieseking.V.P * Gk_Gies k₁ k₂).val i.1 i.2) Gieseking.P_log2 =
      (Real.log 2 : ℂ) := by
  simp only [Gieseking.P_log2, map_sub, map_mul, aeval_C, Gieseking.aeval_linForm,
    VP_Gk_Gies_mulVec_v0, Pi.add_apply, Pi.smul_apply, Gieseking.VP_mulVec_C_comm_wFalse,
    Gieseking.VP_mulVec_C_comm_wTrue, smul_zero, add_zero, Gieseking.VP_v0_wFalse,
    Gieseking.VP_v0_wTrue]
  have h12 : algebraMap Gieseking.K0 ℂ (1 / 2 : Gieseking.K0) = (1 / 2 : ℂ) := by
    simp only [map_div₀, map_one, map_ofNat]
  rw [h12]
  ring

lemma aeval_Gies_P_Gies_Gk (k₁ k₂ : ℕ) :
    MvPolynomial.aeval (fun i => (Gieseking.V.P * Gk_Gies k₁ k₂).val i.1 i.2) Gieseking.P_Gies =
      (Gieseking.giesekingConstant : ℂ) + (k₁ : ℂ) * lam_Gies₁ + (k₂ : ℂ) * lam_Gies₂ := by
  simp only [Gieseking.P_Gies, map_mul, map_add, map_sub, map_pow, aeval_C, aeval_Gies_P_pi_Gk,
    aeval_Gies_P_log2_Gk, Gieseking.aeval_linForm, VP_Gk_Gies_mulVec_v0, Pi.add_apply, Pi.smul_apply,
    Gieseking.VP_mulVec_C_comm_wFT, smul_eq_mul, Gieseking.VP_v0_wFT]
  have hi : algebraMap Gieseking.K0 ℂ Gieseking.iK0 = I := rfl
  have h9 : algebraMap Gieseking.K0 ℂ (1 / 9 : Gieseking.K0) = (1 / 9 : ℂ) := by
    simp only [map_div₀, map_one, map_ofNat]
  have h2i3 : algebraMap Gieseking.K0 ℂ (2 * Gieseking.iK0 / 3) = 2 * I / 3 := by
    simp only [map_div₀, map_mul, map_ofNat, hi]
  rw [hi, h9, h2i3]
  calc I * (-((Real.pi ^ 2 / 9 : ℝ) : ℂ) + (2 * I * Real.pi / 3) * (Real.log 2 : ℂ) -
        I * (Gieseking.giesekingConstant : ℂ) +
        ((k₁ : ℂ) * e3 (c_Gies σ₁GK) + (k₂ : ℂ) * e3 (c_Gies σ₂GK)) * (-4 * (Real.pi : ℂ) ^ 2) +
        (1 / 9 : ℂ) * (Real.pi : ℂ) ^ 2 - (2 * I / 3) * (Real.pi : ℂ) * (Real.log 2 : ℂ))
      = -I ^ 2 * (Gieseking.giesekingConstant : ℂ) +
        (k₁ : ℂ) * (-4 * I * e3 (c_Gies σ₁GK) * (Real.pi : ℂ) ^ 2) +
        (k₂ : ℂ) * (-4 * I * e3 (c_Gies σ₂GK) * (Real.pi : ℂ) ^ 2) := by
          push_cast; ring
    _ = (Gieseking.giesekingConstant : ℂ) + (k₁ : ℂ) * lam_Gies₁ + (k₂ : ℂ) * lam_Gies₂ := by
          rw [Complex.I_sq]; dsimp [lam_Gies₁, lam_Gies₂]; ring

/-! ## Lifted `MvPolynomial` observables over `Gieseking.K0` -/

abbrev JointIdx := (Word Bool 2 ⊕ Word Bool 2) × (Word Bool 2 ⊕ Word Bool 2)

def J_Cat : MvPolynomial JointIdx Gieseking.K0 :=
  MvPolynomial.rename (fun p => (Sum.inl p.1, Sum.inl p.2))
    (Catalan.P_G.map (IntermediateField.inclusion hCat_le_Gies).toRingHom)

def J_Gies : MvPolynomial JointIdx Gieseking.K0 :=
  MvPolynomial.rename (fun p => (Sum.inr p.1, Sum.inr p.2)) Gieseking.P_Gies

def J_pi : MvPolynomial JointIdx Gieseking.K0 :=
  MvPolynomial.rename (fun p => (Sum.inr p.1, Sum.inr p.2)) Gieseking.P_pi

def J_log2 : MvPolynomial JointIdx Gieseking.K0 :=
  MvPolynomial.rename (fun p => (Sum.inr p.1, Sum.inr p.2)) Gieseking.P_log2

lemma aeval_rename_inl {ι J : Type*} {K L : IntermediateField ℚ ℂ} (hKL : K ≤ L)
    (A : Matrix ι ι ℂ)
    (M : Matrix (ι ⊕ J) (ι ⊕ J) ℂ)
    (hM : ∀ u w, M (Sum.inl u) (Sum.inl w) = A u w)
    (P : MvPolynomial (ι × ι) K) :
    MvPolynomial.aeval (fun i : (ι ⊕ J) × (ι ⊕ J) => M i.1 i.2)
      (MvPolynomial.rename (fun p => (Sum.inl p.1, Sum.inl p.2))
        (P.map (IntermediateField.inclusion hKL).toRingHom)) =
      MvPolynomial.aeval (fun i => A i.1 i.2) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.map_C, MvPolynomial.rename_C, MvPolynomial.aeval_C]
    rfl
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.aeval_X]
    rw [ih, hM i.1 i.2]

lemma aeval_rename_inr (B : Matrix (Word Bool 2) (Word Bool 2) ℂ)
    (M : Matrix (Word Bool 2 ⊕ Word Bool 2) (Word Bool 2 ⊕ Word Bool 2) ℂ)
    (hM : ∀ u w, M (Sum.inr u) (Sum.inr w) = B u w)
    (P : MvPolynomial (Word Bool 2 × Word Bool 2) Gieseking.K0) :
    MvPolynomial.aeval (fun i : JointIdx => M i.1 i.2)
      (MvPolynomial.rename (fun p => (Sum.inr p.1, Sum.inr p.2)) P) =
      MvPolynomial.aeval (fun i => B i.1 i.2) P := by
  rw [MvPolynomial.aeval_rename]
  have hfun : (fun i : Word Bool 2 × Word Bool 2 => M (Sum.inr i.1) (Sum.inr i.2)) =
      fun i => B i.1 i.2 := funext fun i => hM i.1 i.2
  rw [Function.comp_def, hfun]

lemma aeval_J_VP :
    MvPolynomial.aeval (fun i : JointIdx => V_joint.P.val i.1 i.2) J_Cat =
        (Catalan.catalanConstant : ℂ) ∧
    MvPolynomial.aeval (fun i : JointIdx => V_joint.P.val i.1 i.2) J_Gies =
        (Gieseking.giesekingConstant : ℂ) ∧
    MvPolynomial.aeval (fun i : JointIdx => V_joint.P.val i.1 i.2) J_pi = (Real.pi : ℂ) ∧
    MvPolynomial.aeval (fun i : JointIdx => V_joint.P.val i.1 i.2) J_log2 = (Real.log 2 : ℂ) := by
  have hinl (u w : Word Bool 2) :
      V_joint.P.val (Sum.inl u) (Sum.inl w) = Catalan.V.P.val u w := by
    rw [V_joint_P_eq, Groups.glSum_val, Matrix.fromBlocks_apply₁₁]
  have hinr (u w : Word Bool 2) :
      V_joint.P.val (Sum.inr u) (Sum.inr w) = Gieseking.V.P.val u w := by
    rw [V_joint_P_eq, Groups.glSum_val, Matrix.fromBlocks_apply₂₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [J_Cat]
    rw [aeval_rename_inl hCat_le_Gies Catalan.V.P.val V_joint.P.val hinl]
    exact Catalan.aeval_P_G_VP
  · dsimp only [J_Gies]
    rw [aeval_rename_inr Gieseking.V.P.val V_joint.P.val hinr]
    exact Gieseking.aeval_P_Gies_VP
  · dsimp only [J_pi]
    rw [aeval_rename_inr Gieseking.V.P.val V_joint.P.val hinr]
    exact Gieseking.aeval_P_pi_VP
  · dsimp only [J_log2]
    rw [aeval_rename_inr Gieseking.V.P.val V_joint.P.val hinr]
    exact Gieseking.aeval_P_log2_VP

lemma aeval_J_Gk (k₁ k₂ : ℕ) :
    MvPolynomial.aeval (fun i : JointIdx => (V_joint.P * Gk_joint k₁ k₂).val i.1 i.2) J_Cat =
        (Catalan.catalanConstant : ℂ) + (k₁ : ℂ) * lam_Cat₁ + (k₂ : ℂ) * lam_Cat₂ ∧
    MvPolynomial.aeval (fun i : JointIdx => (V_joint.P * Gk_joint k₁ k₂).val i.1 i.2) J_Gies =
        (Gieseking.giesekingConstant : ℂ) + (k₁ : ℂ) * lam_Gies₁ + (k₂ : ℂ) * lam_Gies₂ ∧
    MvPolynomial.aeval (fun i : JointIdx => (V_joint.P * Gk_joint k₁ k₂).val i.1 i.2) J_pi =
        (Real.pi : ℂ) ∧
    MvPolynomial.aeval (fun i : JointIdx => (V_joint.P * Gk_joint k₁ k₂).val i.1 i.2) J_log2 =
        (Real.log 2 : ℂ) := by
  have hinl (u w : Word Bool 2) :
      (V_joint.P * Gk_joint k₁ k₂).val (Sum.inl u) (Sum.inl w) =
        (Catalan.V.P * Gk_Cat k₁ k₂).val u w := by
    rw [V_joint_P_mul_Gk_eq, Groups.glSum_val, Matrix.fromBlocks_apply₁₁]
  have hinr (u w : Word Bool 2) :
      (V_joint.P * Gk_joint k₁ k₂).val (Sum.inr u) (Sum.inr w) =
        (Gieseking.V.P * Gk_Gies k₁ k₂).val u w := by
    rw [V_joint_P_mul_Gk_eq, Groups.glSum_val, Matrix.fromBlocks_apply₂₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [J_Cat]
    rw [aeval_rename_inl hCat_le_Gies (Catalan.V.P * Gk_Cat k₁ k₂).val _ hinl]
    exact aeval_Cat_P_G_Gk k₁ k₂
  · dsimp only [J_Gies]
    rw [aeval_rename_inr (Gieseking.V.P * Gk_Gies k₁ k₂).val _ hinr]
    exact aeval_Gies_P_Gies_Gk k₁ k₂
  · dsimp only [J_pi]
    rw [aeval_rename_inr (Gieseking.V.P * Gk_Gies k₁ k₂).val _ hinr]
    exact aeval_Gies_P_pi_Gk k₁ k₂
  · dsimp only [J_log2]
    rw [aeval_rename_inr (Gieseking.V.P * Gk_Gies k₁ k₂).val _ hinr]
    exact aeval_Gies_P_log2_Gk k₁ k₂

/-! ## Algebraic independence of `π`, `log 2`, `G`, and `Cl₂(π/3)` -/

lemma algebraicIndependent_K0_catalan_gieseking_pi_log2 :
    AlgebraicIndependent Gieseking.K0
      ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ),
        (Real.pi : ℂ), (Real.log 2 : ℂ)] := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro F₁ F₂ hF
  apply sub_eq_zero.mp
  set F0 : MvPolynomial (Fin 4) Gieseking.K0 := F₁ - F₂
  have hF0 : MvPolynomial.aeval
      ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ),
        (Real.pi : ℂ), (Real.log 2 : ℂ)] F0 = 0 := by
    simp only [F0, map_sub, hF, sub_self]
  let f : MvPolynomial JointIdx Gieseking.K0 :=
    MvPolynomial.bind₁ ![J_Cat, J_Gies, J_pi, J_log2] F0
  have hf : MvPolynomial.aeval (fun i => V_joint.P.val i.1 i.2) f = 0 := by
    dsimp only [f]
    rw [MvPolynomial.aeval_bind₁]
    have hvec : (fun i : Fin 4 =>
        MvPolynomial.aeval (fun j : JointIdx => V_joint.P.val j.1 j.2)
          (![J_Cat, J_Gies, J_pi, J_log2] i)) =
        ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ),
          (Real.pi : ℂ), (Real.log 2 : ℂ)] := by
      ext i
      fin_cases i
      · exact aeval_J_VP.1
      · exact aeval_J_VP.2.1
      · exact aeval_J_VP.2.2.1
      · exact aeval_J_VP.2.2.2
    rw [hvec]
    exact hF0
  have hqual (k₁ k₂ : ℕ) :
      MvPolynomial.aeval
        ![(Catalan.catalanConstant : ℂ) + (k₁ : ℂ) * lam_Cat₁ + (k₂ : ℂ) * lam_Cat₂,
          (Gieseking.giesekingConstant : ℂ) + (k₁ : ℂ) * lam_Gies₁ + (k₂ : ℂ) * lam_Gies₂,
          (Real.pi : ℂ), (Real.log 2 : ℂ)] F0 = 0 := by
    have hk := LoopD.DQual.assembled V_joint hReady_joint hCont_joint f hf Catalan.p3 e3
      (σ₁GK ^ k₁ * σ₂GK ^ k₂)
    dsimp only [f] at hk
    rw [MvPolynomial.aeval_bind₁] at hk
    have hvec : (fun i : Fin 4 =>
        MvPolynomial.aeval (fun j : JointIdx => (V_joint.P * Gk_joint k₁ k₂).val j.1 j.2)
          (![J_Cat, J_Gies, J_pi, J_log2] i)) =
        ![(Catalan.catalanConstant : ℂ) + (k₁ : ℂ) * lam_Cat₁ + (k₂ : ℂ) * lam_Cat₂,
          (Gieseking.giesekingConstant : ℂ) + (k₁ : ℂ) * lam_Gies₁ + (k₂ : ℂ) * lam_Gies₂,
          (Real.pi : ℂ), (Real.log 2 : ℂ)] := by
      ext i
      fin_cases i
      · exact (aeval_J_Gk k₁ k₂).1
      · exact (aeval_J_Gk k₁ k₂).2.1
      · exact (aeval_J_Gk k₁ k₂).2.2.1
      · exact (aeval_J_Gk k₁ k₂).2.2.2
    change MvPolynomial.aeval (fun i => MvPolynomial.aeval
        (fun j => (V_joint.P * Gk_joint k₁ k₂).val j.1 j.2)
          (![J_Cat, J_Gies, J_pi, J_log2] i)) F0 = 0 at hk
    rwa [hvec] at hk
  let e4 := MvPolynomial.finSuccEquiv Gieseking.K0 3
  let e3 := MvPolynomial.finSuccEquiv Gieseking.K0 2
  let ev23 : MvPolynomial (Fin 2) Gieseking.K0 →ₐ[Gieseking.K0] ℂ :=
    MvPolynomial.aeval ![(Real.pi : ℂ), (Real.log 2 : ℂ)]
  let P₁ : Polynomial (Polynomial (MvPolynomial (Fin 2) Gieseking.K0)) :=
    (e4 F0).map e3.toRingHom
  let P₂ : Polynomial (Polynomial ℂ) :=
    P₁.map (Polynomial.mapAlgHom ev23).toRingHom
  have hP₂_eval (x y : ℂ) :
      (P₂.map (Polynomial.aeval y).toRingHom).eval x =
        MvPolynomial.aeval ![x, y, (Real.pi : ℂ), (Real.log 2 : ℂ)] F0 := by
    let ψ : MvPolynomial (Fin 3) Gieseking.K0 →ₐ[Gieseking.K0] ℂ :=
      ((Polynomial.aeval y).restrictScalars Gieseking.K0).comp
        ((Polynomial.mapAlgHom ev23).comp e3.toAlgHom)
    let Φ : MvPolynomial (Fin 4) Gieseking.K0 →ₐ[Gieseking.K0] ℂ :=
      ((Polynomial.aeval x).restrictScalars Gieseking.K0).comp
        ((Polynomial.mapAlgHom ψ).comp e4.toAlgHom)
    have hΦ : Φ = MvPolynomial.aeval ![x, y, (Real.pi : ℂ), (Real.log 2 : ℂ)] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [Φ, e4, MvPolynomial.finSuccEquiv_X_zero]
      · change Polynomial.aeval x (Polynomial.map ψ.toRingHom (e4 (X (0 : Fin 3).succ))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp [ψ, e3, MvPolynomial.finSuccEquiv_X_zero]
      · change Polynomial.aeval x (Polynomial.map ψ.toRingHom (e4 (X (1 : Fin 3).succ))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp only [Polynomial.map_C, Polynomial.aeval_C, Fin.isValue]
        change Polynomial.aeval y (Polynomial.map ev23.toRingHom (e3 (X (0 : Fin 2).succ))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp [ev23]
      · change Polynomial.aeval x (Polynomial.map ψ.toRingHom (e4 (X (2 : Fin 3).succ))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp only [Polynomial.map_C, Polynomial.aeval_C, Fin.isValue]
        change Polynomial.aeval y (Polynomial.map ev23.toRingHom (e3 (X (1 : Fin 2).succ))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp [ev23]
    have hLHS : Φ F0 = (P₂.map (Polynomial.aeval y).toRingHom).eval x := by
      change Polynomial.eval x ((e4 F0).map ψ.toRingHom) = _
      dsimp [P₂, P₁]
      rw [Polynomial.map_map, Polynomial.map_map]
      rfl
    rw [← hLHS, hΦ]
  have hsub_eval (p q : Polynomial ℂ) (t : ℂ) :
      ((P₂.map (Polynomial.aeval q).toRingHom).eval p).eval t =
        (P₂.map (Polynomial.aeval (q.eval t)).toRingHom).eval (p.eval t) := by
    have hring : (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom.comp
        (Polynomial.aeval q : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom =
        (Polynomial.aeval (q.eval t) : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro c; simp
      · simp
    have heval_eq (r : Polynomial ℂ) :
        r.eval t = (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom r := by
      simp
    rw [Polynomial.eval_map, Polynomial.eval_map, heval_eq, Polynomial.hom_eval₂, hring, ← heval_eq]
  have hline1 (k₂ : ℕ) (t : ℂ) :
      (P₂.map (Polynomial.aeval
          ((Gieseking.giesekingConstant : ℂ) + t * lam_Gies₁ + (k₂ : ℂ) * lam_Gies₂)).toRingHom).eval
        ((Catalan.catalanConstant : ℂ) + t * lam_Cat₁ + (k₂ : ℂ) * lam_Cat₂) = 0 := by
    let p₁ : Polynomial ℂ :=
      Polynomial.C ((Catalan.catalanConstant : ℂ) + (k₂ : ℂ) * lam_Cat₂) +
        Polynomial.C lam_Cat₁ * Polynomial.X
    let q₁ : Polynomial ℂ :=
      Polynomial.C ((Gieseking.giesekingConstant : ℂ) + (k₂ : ℂ) * lam_Gies₂) +
        Polynomial.C lam_Gies₁ * Polynomial.X
    let R₁ : Polynomial ℂ := (P₂.map (Polynomial.aeval q₁).toRingHom).eval p₁
    have hR₁ : R₁ = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
      rintro _ ⟨k₁, rfl⟩
      change R₁.eval (k₁ : ℂ) = 0
      dsimp [R₁]
      erw [hsub_eval p₁ q₁ (k₁ : ℂ), hP₂_eval]
      have hp₁ : p₁.eval (k₁ : ℂ) =
          (Catalan.catalanConstant : ℂ) + (k₁ : ℂ) * lam_Cat₁ + (k₂ : ℂ) * lam_Cat₂ := by
        simp [p₁]; ring
      have hq₁ : q₁.eval (k₁ : ℂ) =
          (Gieseking.giesekingConstant : ℂ) + (k₁ : ℂ) * lam_Gies₁ + (k₂ : ℂ) * lam_Gies₂ := by
        simp [q₁]; ring
      rw [hp₁, hq₁]
      exact hqual k₁ k₂
    have ht := congrArg (fun p : Polynomial ℂ => p.eval t) hR₁
    rw [Polynomial.eval_zero] at ht
    dsimp [R₁] at ht
    erw [hsub_eval p₁ q₁ t] at ht
    have hp₁t : p₁.eval t =
        (Catalan.catalanConstant : ℂ) + t * lam_Cat₁ + (k₂ : ℂ) * lam_Cat₂ := by
      simp [p₁]; ring
    have hq₁t : q₁.eval t =
        (Gieseking.giesekingConstant : ℂ) + t * lam_Gies₁ + (k₂ : ℂ) * lam_Gies₂ := by
      simp [q₁]; ring
    rwa [hp₁t, hq₁t] at ht
  have hline2 (t s : ℂ) :
      (P₂.map (Polynomial.aeval
          ((Gieseking.giesekingConstant : ℂ) + t * lam_Gies₁ + s * lam_Gies₂)).toRingHom).eval
        ((Catalan.catalanConstant : ℂ) + t * lam_Cat₁ + s * lam_Cat₂) = 0 := by
    let p₂ : Polynomial ℂ :=
      Polynomial.C ((Catalan.catalanConstant : ℂ) + t * lam_Cat₁) +
        Polynomial.C lam_Cat₂ * Polynomial.X
    let q₂ : Polynomial ℂ :=
      Polynomial.C ((Gieseking.giesekingConstant : ℂ) + t * lam_Gies₁) +
        Polynomial.C lam_Gies₂ * Polynomial.X
    let R₂ : Polynomial ℂ := (P₂.map (Polynomial.aeval q₂).toRingHom).eval p₂
    have hR₂ : R₂ = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
      rintro _ ⟨k₂, rfl⟩
      change R₂.eval (k₂ : ℂ) = 0
      dsimp [R₂]
      erw [hsub_eval p₂ q₂ (k₂ : ℂ)]
      have hp₂ : p₂.eval (k₂ : ℂ) =
          (Catalan.catalanConstant : ℂ) + t * lam_Cat₁ + (k₂ : ℂ) * lam_Cat₂ := by
        simp [p₂]; ring
      have hq₂ : q₂.eval (k₂ : ℂ) =
          (Gieseking.giesekingConstant : ℂ) + t * lam_Gies₁ + (k₂ : ℂ) * lam_Gies₂ := by
        simp [q₂]; ring
      rw [hp₂, hq₂]
      exact hline1 k₂ t
    have hs := congrArg (fun p : Polynomial ℂ => p.eval s) hR₂
    rw [Polynomial.eval_zero] at hs
    dsimp [R₂] at hs
    erw [hsub_eval p₂ q₂ s] at hs
    have hp₂s : p₂.eval s =
        (Catalan.catalanConstant : ℂ) + t * lam_Cat₁ + s * lam_Cat₂ := by
      simp [p₂]; ring
    have hq₂s : q₂.eval s =
        (Gieseking.giesekingConstant : ℂ) + t * lam_Gies₁ + s * lam_Gies₂ := by
      simp [q₂]; ring
    rwa [hp₂s, hq₂s] at hs
  have hall (x y : ℂ) : (P₂.map (Polynomial.aeval y).toRingHom).eval x = 0 := by
    let dx : ℂ := x - (Catalan.catalanConstant : ℂ)
    let dy : ℂ := y - (Gieseking.giesekingConstant : ℂ)
    let t : ℂ := (dx * lam_Gies₂ - dy * lam_Cat₂) / det_lam
    let s : ℂ := (lam_Cat₁ * dy - lam_Gies₁ * dx) / det_lam
    have hx : (Catalan.catalanConstant : ℂ) + t * lam_Cat₁ + s * lam_Cat₂ = x := by
      dsimp [t, s, dx, dy]
      field_simp [det_lam_ne_zero]
      dsimp [det_lam]
      ring
    have hy : (Gieseking.giesekingConstant : ℂ) + t * lam_Gies₁ + s * lam_Gies₂ = y := by
      dsimp [t, s, dx, dy]
      field_simp [det_lam_ne_zero]
      dsimp [det_lam]
      ring
    have hts := hline2 t s
    rwa [hx, hy] at hts
  have hP₂_zero : P₂ = 0 := by
    have hslice (y : ℂ) : P₂.map (Polynomial.aeval y).toRingHom = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.infinite_univ.mono fun x _ => hall x y
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_univ.mono fun y _ => ?_
    have hn := congrArg (fun p : Polynomial ℂ => p.coeff n) (hslice y)
    simpa [Polynomial.coeff_map] using hn
  have hP₁_zero : P₁ = 0 := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    have hpn : (P₁.coeff n).map ev23.toRingHom = 0 := by
      simpa [P₂, Polynomial.coeff_map] using congrArg (fun p : Polynomial (Polynomial ℂ) => p.coeff n) hP₂_zero
    apply Polynomial.ext
    intro m
    rw [Polynomial.coeff_zero]
    have hpm : ev23 ((P₁.coeff n).coeff m) = 0 := by
      simpa [Polynomial.coeff_map] using congrArg (fun p : Polynomial ℂ => p.coeff m) hpn
    have hinj23 : Function.Injective ev23 :=
      algebraicIndependent_iff_injective_aeval.mp Gieseking.algebraicIndependent_K0_pi_log2
    exact hinj23 (hpm.trans (map_zero ev23).symm)
  have he4_zero : e4 F0 = 0 := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    have hn := congrArg (fun p : Polynomial (Polynomial (MvPolynomial (Fin 2) Gieseking.K0)) =>
      p.coeff n) hP₁_zero
    simp only [P₁, Polynomial.coeff_map, Polynomial.coeff_zero] at hn
    exact e3.injective (hn.trans (map_zero e3).symm)
  exact e4.injective (he4_zero.trans (map_zero e4).symm)

/-! ## Crown-jewel transcendence and algebraic independence theorems -/

def figureEightVolume : ℝ := 2 * Gieseking.giesekingConstant

theorem figureEightVolume_eq :
    figureEightVolume = (3 * Real.sqrt 3 / 2) * Gieseking.dirichletL2Chi3 := by
  unfold figureEightVolume
  rw [Gieseking.giesekingConstant_eq]
  ring

theorem algebraicIndependent_pi_log2_catalan_gieseking :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (Gieseking.giesekingConstant : ℂ)] := by
  let perm : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  have hinj : Function.Injective perm := by decide
  have hK0 : AlgebraicIndependent Gieseking.K0
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (Gieseking.giesekingConstant : ℂ)] := by
    have hc := algebraicIndependent_K0_catalan_gieseking_pi_log2.comp perm hinj
    have heq : (![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ),
          (Real.pi : ℂ), (Real.log 2 : ℂ)] ∘ perm) =
        ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
          (Gieseking.giesekingConstant : ℂ)] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hc
  have hQ : AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (Gieseking.giesekingConstant : ℂ)] :=
    hK0.restrictScalars (algebraMap ℚ Gieseking.K0).injective
  exact hQ.algebraicClosure

private lemma algebraicIndependent_K0_scale_index1 {v w : ℂ} (cK0 : Gieseking.K0)
    (hc_ne : cK0 ≠ 0) (hrel : v = (cK0 : ℂ) * w)
    (hAI : AlgebraicIndependent Gieseking.K0
      ![(Catalan.catalanConstant : ℂ), v, (Real.pi : ℂ), (Real.log 2 : ℂ)]) :
    AlgebraicIndependent Gieseking.K0
      ![(Catalan.catalanConstant : ℂ), w, (Real.pi : ℂ), (Real.log 2 : ℂ)] := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro F₁ F₂ hF
  apply sub_eq_zero.mp
  set F0 : MvPolynomial (Fin 4) Gieseking.K0 := F₁ - F₂
  have hF0 : MvPolynomial.aeval
      ![(Catalan.catalanConstant : ℂ), w, (Real.pi : ℂ), (Real.log 2 : ℂ)] F0 = 0 := by
    simp only [F0, map_sub, hF, sub_self]
  let Ψ : MvPolynomial (Fin 4) Gieseking.K0 →ₐ[Gieseking.K0] MvPolynomial (Fin 4) Gieseking.K0 :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C cK0⁻¹ * MvPolynomial.X 1,
      MvPolynomial.X 2, MvPolynomial.X 3]
  let G0 : MvPolynomial (Fin 4) Gieseking.K0 := Ψ F0
  let evG : MvPolynomial (Fin 4) Gieseking.K0 →ₐ[Gieseking.K0] ℂ :=
    MvPolynomial.aeval ![(Catalan.catalanConstant : ℂ), v, (Real.pi : ℂ), (Real.log 2 : ℂ)]
  have hcC_ne : (cK0 : ℂ) ≠ 0 := fun h => hc_ne (Subtype.ext h)
  have hev_eq : evG.comp Ψ =
      MvPolynomial.aeval ![(Catalan.catalanConstant : ℂ), w, (Real.pi : ℂ), (Real.log 2 : ℂ)] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [Ψ, evG]
    · simp [Ψ, evG, hrel]
      field_simp [hcC_ne]
    · simp [Ψ, evG]
    · simp [Ψ, evG]
  have hG0 : evG G0 = 0 := by
    change (evG.comp Ψ) F0 = 0
    rw [hev_eq]
    exact hF0
  have hinjG := algebraicIndependent_iff_injective_aeval.mp hAI
  have hG0_eq : G0 = 0 := hinjG (hG0.trans (map_zero evG).symm)
  let Φ : MvPolynomial (Fin 4) Gieseking.K0 →ₐ[Gieseking.K0] MvPolynomial (Fin 4) Gieseking.K0 :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.C cK0 * MvPolynomial.X 1,
      MvPolynomial.X 2, MvPolynomial.X 3]
  have hΦ_G0 : Φ G0 = 0 := by rw [hG0_eq, map_zero]
  have hΦ_Ψ : Φ.comp Ψ = AlgHom.id Gieseking.K0 _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [Φ, Ψ]
    · simp [Φ, Ψ]
      rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
    · simp [Φ, Ψ]
    · simp [Φ, Ψ]
  have hΦ_F0 : Φ G0 = F0 := by
    change (Φ.comp Ψ) F0 = F0
    rw [hΦ_Ψ, AlgHom.id_apply]
  rw [← hΦ_F0, hΦ_G0]

theorem algebraicIndependent_pi_log2_L2Chi4_L2Chi3 :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (Gieseking.dirichletL2Chi3 : ℂ)] := by
  let sqrt3K0 : Gieseking.K0 := ⟨Real.sqrt 3, Gieseking.sqrt3_mem_K0⟩
  let cK0 : Gieseking.K0 := (3 / 4 : Gieseking.K0) * sqrt3K0
  have hcK0_val : (cK0 : ℂ) = ((3 * Real.sqrt 3 / 4 : ℝ) : ℂ) := by
    change (3 / 4 : ℂ) * (Real.sqrt 3 : ℂ) = _
    push_cast
    ring
  have hcK0_ne : cK0 ≠ 0 := by
    intro h0
    have hC0 : (cK0 : ℂ) = 0 := congrArg Subtype.val h0
    rw [hcK0_val] at hC0
    have hR0 : 3 * Real.sqrt 3 / 4 = 0 := by exact_mod_cast hC0
    have hpos : (0 : ℝ) < 3 * Real.sqrt 3 / 4 := by positivity
    linarith
  have hrel : (Gieseking.giesekingConstant : ℂ) =
      (cK0 : ℂ) * (Gieseking.dirichletL2Chi3 : ℂ) := by
    rw [hcK0_val]
    exact_mod_cast Gieseking.giesekingConstant_eq
  have hK0_unsorted := algebraicIndependent_K0_scale_index1 cK0 hcK0_ne hrel
    algebraicIndependent_K0_catalan_gieseking_pi_log2
  let perm : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  have hinj : Function.Injective perm := by decide
  have hK0 : AlgebraicIndependent Gieseking.K0
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (Gieseking.dirichletL2Chi3 : ℂ)] := by
    have hc := hK0_unsorted.comp perm hinj
    have heq : (![(Catalan.catalanConstant : ℂ), (Gieseking.dirichletL2Chi3 : ℂ),
          (Real.pi : ℂ), (Real.log 2 : ℂ)] ∘ perm) =
        ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
          (Gieseking.dirichletL2Chi3 : ℂ)] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hc
  have hQ : AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (Gieseking.dirichletL2Chi3 : ℂ)] :=
    hK0.restrictScalars (algebraMap ℚ Gieseking.K0).injective
  exact hQ.algebraicClosure

theorem algebraicIndependent_catalan_gieseking :
    AlgebraicIndependent ℚ
      ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)] := by
  let f : Fin 2 → Fin 4 := ![2, 3]
  have hinj : Function.Injective f := by decide
  have hc := algebraicIndependent_pi_log2_catalan_gieseking.comp f hinj
  have heq : (![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (Gieseking.giesekingConstant : ℂ)] ∘ f) =
      ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)] := by
    ext i; fin_cases i <;> rfl
  rw [heq] at hc
  exact hc.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective

theorem algebraicIndependent_pi_log2_catalan_figureEightVolume :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (figureEightVolume : ℂ)] := by
  let cK0 : Gieseking.K0 := (1 / 2 : Gieseking.K0)
  have hcK0_ne : cK0 ≠ 0 := by norm_num
  have hrel : (Gieseking.giesekingConstant : ℂ) = (cK0 : ℂ) * (figureEightVolume : ℂ) := by
    change (Gieseking.giesekingConstant : ℂ) = (1 / 2 : ℂ) * ((2 * Gieseking.giesekingConstant : ℝ) : ℂ)
    push_cast
    ring
  have hK0_unsorted := algebraicIndependent_K0_scale_index1 cK0 hcK0_ne hrel
    algebraicIndependent_K0_catalan_gieseking_pi_log2
  let perm : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  have hinj : Function.Injective perm := by decide
  have hK0 : AlgebraicIndependent Gieseking.K0
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (figureEightVolume : ℂ)] := by
    have hc := hK0_unsorted.comp perm hinj
    have heq : (![(Catalan.catalanConstant : ℂ), (figureEightVolume : ℂ),
          (Real.pi : ℂ), (Real.log 2 : ℂ)] ∘ perm) =
        ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
          (figureEightVolume : ℂ)] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hc
  have hQ : AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ),
        (figureEightVolume : ℂ)] :=
    hK0.restrictScalars (algebraMap ℚ Gieseking.K0).injective
  exact hQ.algebraicClosure

theorem catalan_div_gieseking_transcendental :
    Transcendental ℚ (Catalan.catalanConstant / Gieseking.giesekingConstant) := by
  have hGies_ne : (Gieseking.giesekingConstant : ℂ) ≠ 0 := by
    intro h0
    have hR0 : Gieseking.giesekingConstant = 0 := by exact_mod_cast h0
    apply Gieseking.giesekingConstant_transcendental
    rw [hR0]
    exact isAlgebraic_zero
  intro ⟨p, hp0, hp⟩
  have hpC : Polynomial.aeval
      ((Catalan.catalanConstant : ℂ) / (Gieseking.giesekingConstant : ℂ)) p = 0 := by
    have h0 := congrArg (algebraMap ℝ ℂ) hp
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, map_div₀] at h0
    have hring : (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
      RingHom.ext fun q => by simp
    rw [Polynomial.aeval_def]
    rwa [hring] at h0
  let d : ℕ := p.natDegree
  let Q : MvPolynomial (Fin 2) ℚ :=
    ∑ i ∈ Finset.range (d + 1),
      MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i)
  have hQ_zero : MvPolynomial.aeval
      ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)] Q = 0 := by
    have hmul : (Gieseking.giesekingConstant : ℂ) ^ d *
        Polynomial.aeval
          ((Catalan.catalanConstant : ℂ) / (Gieseking.giesekingConstant : ℂ)) p = 0 := by
      rw [hpC, mul_zero]
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum] at hmul
    simp only [Algebra.smul_def] at hmul
    have hsum : MvPolynomial.aeval
        ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)] Q =
        ∑ i ∈ Finset.range (d + 1), (Gieseking.giesekingConstant : ℂ) ^ d *
          (algebraMap ℚ ℂ (p.coeff i) *
            ((Catalan.catalanConstant : ℂ) / (Gieseking.giesekingConstant : ℂ)) ^ i) := by
      simp only [Q, map_sum, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [div_pow, show (Gieseking.giesekingConstant : ℂ) ^ d =
        (Gieseking.giesekingConstant : ℂ) ^ i * (Gieseking.giesekingConstant : ℂ) ^ (d - i) by
          rw [← pow_add, Nat.add_sub_of_le hid]]
      field_simp [hGies_ne]
    rw [hsum]
    exact hmul
  have hQ_eq0 : Q = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp algebraicIndependent_catalan_gieseking)
      (hQ_zero.trans (map_zero _).symm)
  have hpoly_zero : MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℚ)] Q = 0 := by
    rw [hQ_eq0, map_zero]
  have hpoly_eq : MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℚ)] Q = p := by
    simp only [Q, map_sum, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, one_pow, mul_one, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact (Polynomial.as_sum_range_C_mul_X_pow p).symm
  rw [hpoly_eq] at hpoly_zero
  exact hp0 hpoly_zero

theorem catalan_add_gieseking_transcendental :
    Transcendental ℚ (Catalan.catalanConstant + Gieseking.giesekingConstant) := by
  intro ⟨p, hp0, hp⟩
  have hpC : Polynomial.aeval
      ((Catalan.catalanConstant : ℂ) + (Gieseking.giesekingConstant : ℂ)) p = 0 := by
    have h0 := congrArg (algebraMap ℝ ℂ) hp
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, map_add] at h0
    have hring : (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
      RingHom.ext fun q => by simp
    rw [Polynomial.aeval_def]
    rwa [hring] at h0
  let Q : MvPolynomial (Fin 2) ℚ :=
    Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) p
  have hQ_zero : MvPolynomial.aeval
      ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)] Q = 0 := by
    dsimp [Q]
    rw [Polynomial.aeval_def, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    have hcomp : (MvPolynomial.aeval
        ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)]).toRingHom.comp
        (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) = algebraMap ℚ ℂ := by
      ext q; simp
    erw [hcomp]
    simpa [Polynomial.aeval_def] using hpC
  have hQ_eq0 : Q = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp algebraicIndependent_catalan_gieseking)
      (hQ_zero.trans (map_zero _).symm)
  have hpoly_zero : MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℚ)] Q = 0 := by
    rw [hQ_eq0, map_zero]
  have hpoly_eq : MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℚ)] Q = p := by
    dsimp [Q]
    rw [Polynomial.aeval_def, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    have hcomp : (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℚ)]).toRingHom.comp
        (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) = algebraMap ℚ (Polynomial ℚ) := by
      ext q; simp
    erw [hcomp]
    simp [Polynomial.aeval_def]
  rw [hpoly_eq] at hpoly_zero
  exact hp0 hpoly_zero

end OAI.NumberTheory.Transcendence.Joint
