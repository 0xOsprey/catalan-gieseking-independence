module

public import OAI.NumberTheory.Transcendence.Joint.JointMain
public import OAI.NumberTheory.Transcendence.Catalan.HeisenbergCover
public import OAI.NumberTheory.Transcendence.Gieseking.HeisenbergCover
public import OAI.NumberTheory.Transcendence.Arith.Local.CycBridge
import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Grand

open Complex IntermediateField Curves Analytic Series Matrix Arith.Local

attribute [local instance] Curves.analyticCurve

local instance instCurveTopoGrand : CurveTopo := CurveTopo.assembled
local instance instPerfectGrand : Curves.Perfect := Perfect.assembled
local instance instFreeLineGrand : FreeLine := FreeLine.assembled
local instance instProGaloisGrand : ProGalois := ProGalois.assembled

abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

instance instFactTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Weight-1 2-adic cyclotomic Galois action on `poleLine` loops -/

section PoleLine2Adic

variable {K : IntermediateField ℚ ℂ} (poles : Bool ↪ K)

lemma isUnit_natCast_poleLine (m : ℕ) (hm : m ≠ 0) :
    IsUnit ((m : ℕ) : (poleLine poles).R) := by
  have hmK : IsUnit ((m : ℕ) : K) := Ne.isUnit (Nat.cast_ne_zero.mpr hm)
  simpa using hmK.map (algebraMap K (poleLine poles).R)

def kummerRoot2 (i : Bool) (n : ℕ) : EtRoot (poleLine poles).R where
  n := 2 ^ n
  ne := pow_ne_zero n (by decide)
  t := (poleUnit poles i).val
  t_unit := (poleUnit poles i).isUnit
  n_unit := isUnit_natCast_poleLine poles (2 ^ n) (pow_ne_zero n (by decide))

abbrev kummerEt2 (i : Bool) (n : ℕ) : FinEt K (poleLine poles).R :=
  FinEt.of K (poleLine poles).R (kummerRoot2 poles i n).Alg

def kummerToHom2 {i : Bool} {n : ℕ} {x : Sol (algebraMap K ℂ) (poleLine poles).R}
    (u : (kummerEt2 poles i n).Fiber x) : (kummerRoot2 poles i n).Alg →+* ℂ :=
  u.toRingHom

def kummerEval2 {i : Bool} {n : ℕ} {x : Sol (algebraMap K ℂ) (poleLine poles).R}
    (u : (kummerEt2 poles i n).Fiber x) : ℂ :=
  kummerToHom2 poles u (kummerRoot2 poles i n).root

lemma kummerEval2_pow {i : Bool} {n : ℕ} {x : Sol (algebraMap K ℂ) (poleLine poles).R}
    (u : (kummerEt2 poles i n).Fiber x) :
    (kummerEval2 poles u) ^ (2 ^ n) = x (poleUnit poles i).val := by
  dsimp [kummerEval2]
  change (kummerToHom2 poles u (kummerRoot2 poles i n).root) ^ (kummerRoot2 poles i n).n = _
  rw [← map_pow, (kummerRoot2 poles i n).root_pow]
  exact u.commutes (kummerRoot2 poles i n).t

lemma kummerEval2_ne_zero {i : Bool} {n : ℕ} {x : Sol (algebraMap K ℂ) (poleLine poles).R}
    (u : (kummerEt2 poles i n).Fiber x) : kummerEval2 poles u ≠ 0 := by
  intro hz
  have hp := kummerEval2_pow poles u
  rw [hz, zero_pow (pow_ne_zero n (by decide))] at hp
  exact ((poleUnit poles i).isUnit.map x.toRingHom).ne_zero hp.symm

private lemma finite_roots_pow_eq_one (m : ℕ) (hm : m ≠ 0) :
    {z : ℂ | z ^ m = 1}.Finite := by
  have hne : (Polynomial.X ^ m - 1 : Polynomial ℂ) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) 1
  have hsub : {z : ℂ | z ^ m = 1} ⊆ {z : ℂ | (Polynomial.X ^ m - 1 : Polynomial ℂ).IsRoot z} := by
    intro z hz
    simpa [Polynomial.IsRoot.def, sub_eq_zero] using hz
  exact (Polynomial.finite_setOfPred_isRoot hne).subset hsub

theorem kummerEt2_tr_of (i : Bool) (n : ℕ)
    {x y : Sol (algebraMap K ℂ) (poleLine poles).R}
    (γ : πpath x y) (u : (kummerEt2 poles i n).Fiber x) :
    kummerEval2 poles ((kummerEt2 poles i n).tr (.of γ) u) =
      kummerEval2 poles u *
        Complex.exp ((1 / ((2 ^ n : ℕ) : ℂ)) *
          iteratedIntegral γ [oneForm (algebraMap K ℂ) (poleDlog poles i)]) := by
  let ι := algebraMap K ℂ
  let B := kummerEt2 poles i n
  let P := kummerRoot2 poles i n
  let hp : IsCoveringMap (B.proj ι) := (B.proj_finCovering ι).covering
  let a : Pfiber (B.proj ι) x := (B.fiberEquiv x).symm u
  let b' : Pfiber (B.proj ι) y := hp.monodromy γ a
  have hv_eq : B.tr (.of γ) u = B.fiberEquiv y b' := by
    rw [FinEt.tr, PathAction.proAct_of]
    rfl
  obtain ⟨Γ, hΓ⟩ := (Covering.monodromy_eq_iff hp γ a b').mp rfl
  let Γ₀ : Path a.val b'.val := Γ.out
  have hΓmk : Path.Homotopic.Quotient.mk Γ₀ = Γ := Quotient.out_eq Γ
  let projC : C(Sol ι B, Sol ι (poleLine poles).R) := ⟨B.proj ι, hp.continuous⟩
  let qPath : Path (B.proj ι a.val) (B.proj ι b'.val) := Γ₀.map hp.continuous
  have hqPath_eq : Path.Homotopic.Quotient.mk qPath = γ.cast a.property b'.property := by
    change (Path.Homotopic.Quotient.mk Γ₀).map projC = _
    rw [hΓmk]
    exact hΓ
  let ω := oneForm ι (poleDlog poles i)
  let Ival : unitInterval → ℂ := fun t =>
    iteratedIntegral (.mk (qPath.subpath 0 t)) [ω]
  have hIval_cont : Continuous Ival := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (single_deriv ..).branch_continuousAt qPath.continuous.continuousAt
      (branchAt_subpath qPath 0 t)
  have hu0 : kummerToHom2 poles (B.fiberEquiv _ ⟨Γ₀ 0, rfl⟩) P.root = kummerEval2 poles u := by
    change (Γ₀ 0).toRingHom (P.root : B.carrier) = _
    rw [Γ₀.source]; rfl
  have hu1 : kummerToHom2 poles (B.fiberEquiv _ ⟨Γ₀ 1, rfl⟩) P.root =
      kummerEval2 poles (B.tr (.of γ) u) := by
    change (Γ₀ 1).toRingHom (P.root : B.carrier) = _
    rw [Γ₀.target, hv_eq]; rfl
  have hg_ne (t : unitInterval) : (Γ₀ t).toRingHom (P.root : B.carrier) ≠ 0 := by
    intro h0
    have hpow : (kummerToHom2 poles (B.fiberEquiv _ ⟨Γ₀ t, rfl⟩) P.root) ^ P.n =
        (B.proj ι (Γ₀ t)) P.t := by
      rw [← map_pow, P.root_pow]
      exact (B.fiberEquiv _ ⟨Γ₀ t, rfl⟩).commutes P.t
    have h0' : kummerToHom2 poles (B.fiberEquiv _ ⟨Γ₀ t, rfl⟩) P.root = 0 := h0
    rw [h0', zero_pow P.ne] at hpow
    exact (P.t_unit.map (B.proj ι (Γ₀ t)).toRingHom).ne_zero hpow.symm
  have h0_ne : kummerEval2 poles u ≠ 0 := kummerEval2_ne_zero poles u
  have hcont_g : Continuous (fun t : unitInterval => (Γ₀ t).toRingHom (P.root : B.carrier)) := by
    letI : Algebra K B.carrier := B.alg
    have happly : Continuous (fun s : Sol ι B.carrier => s (P.root : B.carrier)) :=
      Sol.continuous_apply _
    exact happly.comp Γ₀.continuous
  let f : unitInterval → ℂ := fun t =>
    ((Γ₀ t).toRingHom (P.root : B.carrier) / kummerEval2 poles u) /
      Complex.exp ((1 / ((2 ^ n : ℕ) : ℂ)) * Ival t)
  have hf_cont : Continuous f :=
    (hcont_g.div_const _).div (Continuous.cexp (continuous_const.mul hIval_cont))
      (fun _ => Complex.exp_ne_zero _)
  have hpow_t (t : unitInterval) :
      Complex.exp (Ival t) = ((B.proj ι (Γ₀ t)) P.t) / ((B.proj ι (Γ₀ 0)) P.t) := by
    have hmap : Ival t =
        iteratedIntegral ((Path.Homotopic.Quotient.mk (qPath.subpath 0 t)).map
            (poleEquiv poles ι : C(Sol ι (poleLine poles).R, poleDomain (poleMap poles ι))))
          [poleForm (poleMap poles ι) i] := by
      have hpm := congrArg (fun s : Series ℂ Bool .top => s [i])
        (poleHolonomy_map poles (Path.Homotopic.Quotient.mk (qPath.subpath 0 t)) .top)
      simpa [poleHolonomy, holonomy_apply, regularHolonomy_apply, ω, Ival] using hpm.symm
    rw [hmap, exp_single_pole (poleMap poles ι) i]
    have hpt (s : unitInterval) :
        ((poleEquiv poles ι (qPath s) : ℂ) - poleMap poles ι i) = (B.proj ι (Γ₀ s)) P.t := by
      change (B.proj ι (Γ₀ s)) (poleLine poles).t - ι (poles i) =
        (B.proj ι (Γ₀ s)) (poleUnit poles i).val
      rw [poleUnit_val, map_sub, Sol.commutes]
    exact congrArg₂ (· / ·) (hpt t) (hpt 0)
  have hf_pow (t : unitInterval) : (f t) ^ (2 ^ n) = 1 := by
    dsimp [f]
    rw [div_pow, div_pow, ← Complex.exp_nat_mul]
    have h2ne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero n (by decide))
    rw [show ((2 ^ n : ℕ) : ℂ) * ((1 / ((2 ^ n : ℕ) : ℂ)) * Ival t) = Ival t by
      field_simp [h2ne]]
    rw [hpow_t t]
    have hnum : ((Γ₀ t) (P.root : B.carrier)) ^ (2 ^ n) = (B.proj ι (Γ₀ t)) P.t := by
      change (kummerToHom2 poles (B.fiberEquiv _ ⟨Γ₀ t, rfl⟩) P.root) ^ P.n = _
      rw [← map_pow, P.root_pow]
      exact (B.fiberEquiv _ ⟨Γ₀ t, rfl⟩).commutes P.t
    have hden : (kummerEval2 poles u) ^ (2 ^ n) = (B.proj ι (Γ₀ 0)) P.t := by
      rw [← hu0]
      change (kummerToHom2 poles (B.fiberEquiv _ ⟨Γ₀ 0, rfl⟩) P.root) ^ P.n = _
      rw [← map_pow, P.root_pow]
      exact (B.fiberEquiv _ ⟨Γ₀ 0, rfl⟩).commutes P.t
    rw [hnum, hden]
    have hden_ne : (B.proj ι (Γ₀ 0)) P.t ≠ 0 := by rw [← hden]; exact pow_ne_zero _ h0_ne
    have hden2_ne : (B.proj ι (Γ₀ t)) P.t / (B.proj ι (Γ₀ 0)) P.t ≠ 0 :=
      div_ne_zero (by rw [← hnum]; exact pow_ne_zero _ (hg_ne t)) hden_ne
    exact div_self hden2_ne
  have hconst : f 1 = f 0 := by
    have hfin := finite_roots_pow_eq_one (2 ^ n) (pow_ne_zero n (by decide))
    have hsub : Set.range f ⊆ {z : ℂ | z ^ (2 ^ n) = 1} := by
      rintro _ ⟨t, rfl⟩; exact hf_pow t
    exact (hfin.countable.isTotallyDisconnected _ hsub (isPreconnected_range hf_cont)
      (Set.mem_range_self 1) (Set.mem_range_self 0))
  have hf0 : f 0 = 1 := by
    have hsub00 : qPath.subpath 0 0 = Path.refl (qPath 0) := by ext s; simp [Path.subpath]
    have hI0 : Ival 0 = 0 := by
      dsimp [Ival]
      erw [hsub00]
      simp
    dsimp [f]
    rw [hI0]
    change (kummerToHom2 poles (B.fiberEquiv _ ⟨Γ₀ 0, rfl⟩) P.root / kummerEval2 poles u) /
      Complex.exp ((1 / ((2 ^ n : ℕ) : ℂ)) * 0) = 1
    rw [hu0, mul_zero, Complex.exp_zero, div_one, div_self h0_ne]
  have hf1 : f 1 = 1 := hconst.trans hf0
  have hI1 : Ival 1 = iteratedIntegral γ [ω] := by
    dsimp [Ival]
    have hsub01 : qPath.subpath 0 1 = qPath.cast qPath.source qPath.target := by
      ext s r; simp [Path.subpath]; rfl
    have hmk_cast : Path.Homotopic.Quotient.mk (qPath.subpath 0 1) =
        (Path.Homotopic.Quotient.mk qPath).cast qPath.source qPath.target := by
      erw [hsub01]
      exact Quotient.sound ⟨Path.Homotopy.refl _⟩
    erw [hmk_cast, iteratedIntegral_cast, hqPath_eq, iteratedIntegral_cast]
  dsimp [f] at hf1
  have hval1 : (Γ₀ 1) (P.root : B.carrier) = kummerEval2 poles (B.tr (.of γ) u) := hu1
  erw [hval1, hI1, div_eq_one_iff_eq (Complex.exp_ne_zero _), div_eq_iff h0_ne] at hf1
  rw [hf1, mul_comm]

theorem kummerEt2_fiber_nonempty (i : Bool) (n : ℕ)
    (x : Sol (algebraMap K ℂ) (poleLine poles).R) :
    Nonempty ((kummerEt2 poles i n).Fiber x) := by
  let poly : Polynomial ℂ :=
    Polynomial.X ^ (kummerRoot2 poles i n).n - Polynomial.C (x (kummerRoot2 poles i n).t)
  have hnat : poly.natDegree = (kummerRoot2 poles i n).n := by
    dsimp [poly]; exact Polynomial.natDegree_X_pow_sub_C
  have hdeg : poly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hnat
      exact (kummerRoot2 poles i n).ne hnat.symm), hnat]
    exact_mod_cast (kummerRoot2 poles i n).ne
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root poly hdeg
  have hrp : r ^ (kummerRoot2 poles i n).n = x (kummerRoot2 poles i n).t := by
    simpa [poly, Polynomial.IsRoot.def, sub_eq_zero] using hr
  exact ⟨(kummerRoot2 poles i n).lift x.toRingHom r hrp⟩

lemma kummerEt2_loop_chars
    (b : PathBasis (Sol (algebraMap K ℂ) (poleLine poles).R) Bool)
    (hb : ∀ y i j, b.firstPeriod (poleDlog poles) y i j = if i = j then tatePeriod else 0)
    (i : Bool) (n : ℕ) {yc : Sol (algebraMap K ℂ) (poleLine poles).R}
    (u₀ : (kummerEt2 poles i n).Fiber yc) (p : ProPath yc yc) :
    kummerEval2 poles ((kummerEt2 poles i n).tr p u₀) / kummerEval2 poles u₀ =
      (tateChar (2 ^ n) (b.proBetti (ZMod (2 ^ n)) 1 p [i]) : ℂ) := by
  let B := kummerEt2 poles i n
  let χ : ProPath yc yc → ℂ := fun q => kummerEval2 poles (B.tr q u₀) / kummerEval2 poles u₀
  let ψ : ProPath yc yc → ℂ := fun q =>
    (tateChar (2 ^ n) (b.proBetti (ZMod (2 ^ n)) 1 q [i]) : ℂ)
  have hχ_lc : IsLocallyConstant χ :=
    (B.lc yc yc u₀).comp (fun v : B.Fiber yc => kummerEval2 poles v / kummerEval2 poles u₀)
  have hχ_cont : Continuous χ := hχ_lc.continuous
  have hψ_cont : Continuous ψ := by
    have hcoeff : Continuous (fun q : ProPath yc yc => b.proBetti (ZMod (2 ^ n)) 1 q [i]) :=
      (Series.continuous_get [i]).comp b.continuous_proBetti
    have hval : Continuous (fun a : ZMod (2 ^ n) => (tateChar (2 ^ n) a : ℂ)) :=
      continuous_of_discreteTopology
    exact hval.comp hcoeff
  have h_of (γ : πpath yc yc) : χ (.of γ) = ψ (.of γ) := by
    have h0 : kummerEval2 poles u₀ ≠ 0 := kummerEval2_ne_zero poles u₀
    let F_χ : FundamentalGroup (Sol (algebraMap K ℂ) (poleLine poles).R) yc →* ℂ :=
      { toFun := fun g => χ (.of g)
        map_one' := by
          change χ (.refl yc) = 1
          dsimp [χ]; rw [FinEt.tr_refl]
          exact div_self h0
        map_mul' := fun g₁ g₂ => by
          change χ (.of (g₂.trans g₁)) = χ (.of g₁) * χ (.of g₂)
          dsimp [χ]
          rw [kummerEt2_tr_of, kummerEt2_tr_of, kummerEt2_tr_of]
          have htr := iteratedIntegral_trans g₂ g₁ [oneForm (algebraMap K ℂ) (poleDlog poles i)]
          have hadd : iteratedIntegral (g₂.trans g₁) [oneForm (algebraMap K ℂ) (poleDlog poles i)] =
              iteratedIntegral g₁ [oneForm (algebraMap K ℂ) (poleDlog poles i)] +
              iteratedIntegral g₂ [oneForm (algebraMap K ℂ) (poleDlog poles i)] := by
            simpa [Series.sum_splits_cons, add_comm] using htr
          rw [hadd, mul_add, Complex.exp_add]
          field_simp [h0] }
    let F_ψ : FundamentalGroup (Sol (algebraMap K ℂ) (poleLine poles).R) yc →* ℂ :=
      { toFun := fun g => ψ (.of g)
        map_one' := by
          change ψ (.refl yc) = 1
          dsimp [ψ]
          rw [b.proBetti_refl, Series.one_apply]
          simp [AddChar.map_zero_eq_one]
        map_mul' := fun g₁ g₂ => by
          change ψ (.of (g₂.trans g₁)) = ψ (.of g₁) * ψ (.of g₂)
          dsimp [ψ]
          rw [PathBasis.proBetti_of, PathBasis.proBetti_of, PathBasis.proBetti_of,
            b.betti_trans]
          have hmul : (b.betti (ZMod (2 ^ n)) 1 g₁ * b.betti (ZMod (2 ^ n)) 1 g₂) [i] =
              b.betti (ZMod (2 ^ n)) 1 g₁ [i] + b.betti (ZMod (2 ^ n)) 1 g₂ [i] := by
            rw [Series.mul_apply _ _ (by simp), Series.sum_splits_cons]
            simp [add_comm]
          rw [hmul, AddChar.map_add_eq_mul]
          rfl }
    have hgen : ∀ j : Bool, F_χ (b.gen yc j) = F_ψ (b.gen yc j) := by
      intro j
      dsimp [F_χ, F_ψ, χ, ψ]
      rw [kummerEt2_tr_of, PathBasis.proBetti_of, PathBasis.betti_gen, mul_div_cancel_left₀ _ h0]
      have hgen_int :
          iteratedIntegral (b.gen yc j) [oneForm (algebraMap K ℂ) (poleDlog poles i)] =
            if i = j then tatePeriod else 0 := by
        have hfp := hb yc i j
        change regularHolonomy (poleDlog poles) .top (b.gen yc j) [i] = _ at hfp
        rw [regularHolonomy_apply _ _ (by trivial)] at hfp
        simpa [regularWord] using hfp
      rw [hgen_int]
      have hX : ((1 + Series.X j : TWords (ZMod (2 ^ n)) Bool 1) [i]) =
          if j = i then (1 : ZMod (2 ^ n)) else 0 := by
        simp [Series.X_apply]
      rw [hX]
      by_cases hij : i = j
      · subst j
        simp only [ite_true, tateChar_one]
        rw [coe_tateRoot, tatePeriod]
        congr 1
        ring
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji, AddChar.map_zero_eq_one]
    have hhom := b.hom_ext hgen
    exact DFunLike.congr_fun hhom γ
  induction p using ProPath.induction with
  | closed => exact isClosed_eq hχ_cont hψ_cont
  | of γ => exact h_of γ

lemma proBetti2_zmod_pow_coeff
    (b : PathBasis (Sol (algebraMap K ℂ) (poleLine poles).R) Bool)
    (n : ℕ) {x y : Sol (algebraMap K ℂ) (poleLine poles).R}
    (q : ProPath x y) (w : List Bool) (hw : w.length ≤ 1) :
    PadicInt.toZModPow n ((b.proBetti ℤ_[2] 2 q) w) =
      b.proBetti (ZMod (2 ^ n)) 1 q w := by
  have h1 : (trunc (show Bound.fin 1 ≤ .fin 2 by simp)
      (b.proBetti (ZMod (2 ^ n)) 2 q)) w =
      b.proBetti (ZMod (2 ^ n)) 1 q w := by
    rw [b.trunc_proBetti]
  have h2 : (Series.map (ZHat.mod (2 ^ n)) (b.proBetti ZHat 2 q)) w =
      b.proBetti (ZMod (2 ^ n)) 2 q w := by
    rw [b.map_proBetti (ZHat.continuous_mod (2 ^ n)) q]
  have h3 : (Series.map (ZHat.proj two) (b.proBetti ZHat 2 q)) w =
      b.proBetti ℤ_[2] 2 q w := by
    rw [b.map_proBetti (ZHat.continuous_proj two) q]
  rw [Series.trunc_apply _ _ (show Bound.Allows (Bound.fin 1) w.length by simpa using hw)] at h1
  rw [Series.map_apply] at h2 h3
  rw [← h3, ZHat.proj_apply, ← ZHat.mod_prime_pow two n, h2, h1]

theorem galK_loop_weight1_2adic [NumberField K]
    (b : PathBasis (Sol (algebraMap K ℂ) (poleLine poles).R) Bool)
    (hb : ∀ y i j, b.firstPeriod (poleDlog poles) y i j = if i = j then tatePeriod else 0)
    (yPt : Sol (RingHom.id K) (poleLine poles).R)
    (σ : GK K) (ℓ : ProPath (yPt.extend (algebraMap K ℂ)) (yPt.extend (algebraMap K ℂ)))
    (i : Bool) :
    (b.proBetti ℤ_[2] 2 (ProPath.galK yPt yPt σ ℓ)) [i] =
      (cycQ 2 σ.val).val * (b.proBetti ℤ_[2] 2 ℓ) [i] := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [map_mul, cycQ_toZModPow, proBetti2_zmod_pow_coeff poles b n _ [i] (by simp),
    proBetti2_zmod_pow_coeff poles b n _ [i] (by simp)]
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  apply injective_tateChar (2 ^ n)
  apply Subtype.ext
  change (tateChar (2 ^ n) (b.proBetti (ZMod (2 ^ n)) 1 (ProPath.galK yPt yPt σ ℓ) [i]) : ℂ) =
    (tateChar (2 ^ n) ((modCyc (2 ^ n) σ.val).val * b.proBetti (ZMod (2 ^ n)) 1 ℓ [i]) : ℂ)
  rw [← gal_tateChar σ.val]
  obtain ⟨τ, hτ⟩ := galRes_surjective σ.val
  have hτ_coeff : (σ.val (tateChar (2 ^ n) (b.proBetti (ZMod (2 ^ n)) 1 ℓ [i])) : ℂ) =
      τ (tateChar (2 ^ n) (b.proBetti (ZMod (2 ^ n)) 1 ℓ [i]) : ℂ) := by
    rw [← hτ, coe_galRes]
  rw [hτ_coeff]
  obtain ⟨u₀⟩ := kummerEt2_fiber_nonempty poles i n (yPt.extend (algebraMap K ℂ))
  let B := kummerEt2 poles i n
  let hfix : Sol.Conj τ (yPt.extend (algebraMap K ℂ)) (yPt.extend (algebraMap K ℂ)) :=
    yPt.conj_extend_fixed (hτ.symm ▸ σ.2)
  let u₁ : B.Fiber (yPt.extend (algebraMap K ℂ)) := Sol.conj τ hfix u₀
  have hrel : ProPath.GalRel τ ℓ (ProPath.galK yPt yPt σ ℓ) :=
    ProPath.galK_rel yPt yPt σ ℓ hτ
  have hconj : B.tr (ProPath.galK yPt yPt σ ℓ) u₁ = Sol.conj τ hfix (B.tr ℓ u₀) :=
    hrel.tr_conj B u₀
  have hloop1 := kummerEt2_loop_chars poles b hb i n u₁ (ProPath.galK yPt yPt σ ℓ)
  have hloop0 := kummerEt2_loop_chars poles b hb i n u₀ ℓ
  rw [← hloop0, map_div₀]
  rw [← hloop1]
  have hev_u1 : kummerEval2 poles u₁ = τ (kummerEval2 poles u₀) := rfl
  have hev_tr : kummerEval2 poles (B.tr (ProPath.galK yPt yPt σ ℓ) u₁) =
      τ (kummerEval2 poles (B.tr ℓ u₀)) := by
    rw [hconj]
    rfl
  rw [hev_tr, hev_u1]

/-! ## Block lower-triangularity in weight `≤ 2` for `2`-adic Galois action -/

private lemma twords2_mul_word1 {R : Type*} [CommRing R] (a b : TWords R Bool 2) (x : Bool) :
    (a * b) [x] = a [] * b [x] + a [x] * b [] := by
  rw [Series.mul_apply _ _ (by simp), Series.sum_splits_cons, Series.splits_nil]
  simp

private lemma twords2_mul_word2 {R : Type*} [CommRing R] (a b : TWords R Bool 2) (x y : Bool) :
    (a * b) [x, y] = a [] * b [x, y] + a [x] * b [y] + a [x, y] * b [] := by
  rw [Series.mul_apply _ _ (by simp), Series.sum_splits_cons, Series.sum_splits_cons,
    Series.splits_nil]
  simp; ring

def IsBlockLowerTri {R : Type*} [CommRing R] (M : Matrix (Word Bool 2) (Word Bool 2) R)
    (d₀ d₁ d₂ : R) : Prop :=
  (∀ i j : Word Bool 2, i.val.length < j.val.length → M i j = 0) ∧
  (∀ i : Word Bool 2,
    M i i = if i.val.length = 0 then d₀ else if i.val.length = 1 then d₁ else d₂) ∧
  (∀ i j : Word Bool 2, i.val.length = j.val.length → i ≠ j → M i j = 0)

theorem poleLine_gal2_blockLowerTri [NumberField K]
    (b : PathBasis (Sol (algebraMap K ℂ) (poleLine poles).R) Bool)
    (hb : ∀ y i j, b.firstPeriod (poleDlog poles) y i j = if i = j then tatePeriod else 0)
    (xPt yPt : Sol (RingHom.id K) (poleLine poles).R)
    (γ₀ : πpath (xPt.extend (algebraMap K ℂ)) (yPt.extend (algebraMap K ℂ)))
    (σ : GK K) :
    IsBlockLowerTri
      (Matrix.GeneralLinearGroup.map (ZHat.proj two) (b.gal 2 xPt yPt σ)).val
      1 (cycQ 2 σ.val).val ((cycQ 2 σ.val).val ^ 2) := by
  let χ : ℤ_[2] := (cycQ 2 σ.val).val
  let M : Matrix (Word Bool 2) (Word Bool 2) ℤ_[2] :=
    (Matrix.GeneralLinearGroup.map (ZHat.proj two) (b.gal 2 xPt yPt σ)).val
  let p₀ : ProPath (xPt.extend (algebraMap K ℂ)) (yPt.extend (algebraMap K ℂ)) := .of γ₀
  let yc := yPt.extend (algebraMap K ℂ)
  let g (i : Bool) : ProPath yc yc := .of (b.gen yc i)
  have hact (p : ProPath (xPt.extend (algebraMap K ℂ)) yc) :
      M *ᵥ (b.proBetti ℤ_[2] 2 p).coeff =
        (b.proBetti ℤ_[2] 2 (ProPath.galK xPt yPt σ p)).coeff :=
    b.map_gal_proBetti 2 xPt yPt (ZHat.continuous_proj two) σ p
  let u : TWords ℤ_[2] Bool 2 := b.proBetti ℤ_[2] 2 p₀
  let v : TWords ℤ_[2] Bool 2 := b.proBetti ℤ_[2] 2 (ProPath.galK xPt yPt σ p₀)
  let h (i : Bool) : TWords ℤ_[2] Bool 2 := b.proBetti ℤ_[2] 2 (ProPath.galK yPt yPt σ (g i))
  have hu0 : u [] = 1 := b.aug_proBetti (R := ℤ_[2]) (n := 2) p₀
  have hv0 : v [] = 1 := b.aug_proBetti (R := ℤ_[2]) (n := 2) _
  have hh0 (i : Bool) : h i [] = 1 := b.aug_proBetti (R := ℤ_[2]) (n := 2) _
  have hh1 (i k : Bool) : h i [k] = if k = i then χ else 0 := by
    have hg := galK_loop_weight1_2adic poles b hb yPt σ (g i) k
    rw [PathBasis.proBetti_of, b.betti_gen] at hg
    change (h i) [k] = χ * (1 + Series.X i : TWords ℤ_[2] Bool 2) [k] at hg
    rw [hg]
    by_cases hki : k = i
    · subst k; simp [Series.X_apply]
    · have hik : i ≠ k := Ne.symm hki
      simp [Series.X_apply, hki, hik]
  have hpg (i : Bool) : b.proBetti ℤ_[2] 2 (p₀.trans (g i)) = (1 + Series.X i) * u := by
    rw [PathBasis.proBetti_trans, show b.proBetti ℤ_[2] 2 (g i) = 1 + Series.X i from by
      rw [PathBasis.proBetti_of, b.betti_gen]]
  have hpg2 (i j : Bool) :
      b.proBetti ℤ_[2] 2 ((p₀.trans (g i)).trans (g j)) = (1 + Series.X j) * ((1 + Series.X i) * u) := by
    rw [PathBasis.proBetti_trans, hpg i, show b.proBetti ℤ_[2] 2 (g j) = 1 + Series.X j from by
      rw [PathBasis.proBetti_of, b.betti_gen]]
  have hgal_pg (i : Bool) :
      b.proBetti ℤ_[2] 2 (ProPath.galK xPt yPt σ (p₀.trans (g i))) = h i * v := by
    rw [ProPath.galK_trans, PathBasis.proBetti_trans]
  have hgal_pg2 (i j : Bool) :
      b.proBetti ℤ_[2] 2 (ProPath.galK xPt yPt σ ((p₀.trans (g i)).trans (g j))) =
        h j * (h i * v) := by
    rw [ProPath.galK_trans, ProPath.galK_trans, PathBasis.proBetti_trans, PathBasis.proBetti_trans]
  have hact_u : M *ᵥ u.coeff = v.coeff := hact p₀
  have hact_pg (i : Bool) : M *ᵥ (b.proBetti ℤ_[2] 2 (p₀.trans (g i))).coeff = (h i * v).coeff :=
    (hact (p₀.trans (g i))).trans (congrArg Series.coeff (hgal_pg i))
  have hact_pg2 (i j : Bool) :
      M *ᵥ (b.proBetti ℤ_[2] 2 ((p₀.trans (g i)).trans (g j))).coeff = (h j * (h i * v)).coeff :=
    (hact ((p₀.trans (g i)).trans (g j))).trans (congrArg Series.coeff (hgal_pg2 i j))
  have hM_W2 (j i : Bool) :
      M *ᵥ (Series.W [j, i] : TWords ℤ_[2] Bool 2).coeff =
        (χ ^ 2) • (Series.W [j, i] : TWords ℤ_[2] Bool 2).coeff := by
    have hw_eq : (Series.W [j, i] : TWords ℤ_[2] Bool 2) =
        b.proBetti ℤ_[2] 2 ((p₀.trans (g i)).trans (g j)) -
          b.proBetti ℤ_[2] 2 (p₀.trans (g i)) -
          b.proBetti ℤ_[2] 2 (p₀.trans (g j)) + u := by
      rw [hpg2 i j, hpg i, hpg j]
      ext l hl
      rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨d, l'⟩⟩⟩
      · simp [hu0, Series.one_apply, Series.X_apply, Series.W_apply]
      · simp [Series.add_apply, Series.sub_apply, twords2_mul_word1, Series.mul_apply_nil,
          Series.one_apply, Series.X_apply, Series.W_apply, hu0]
      · simp only [Series.add_apply, Series.sub_apply, twords2_mul_word2, twords2_mul_word1,
          Series.mul_apply_nil, Series.one_apply, Series.X_apply, Series.W_apply]
        cases a <;> cases c <;> cases i <;> cases j <;> simp [hu0] <;> ring
      · simp at hl
    have hcoeff_eq :
        (Series.W [j, i] : TWords ℤ_[2] Bool 2).coeff =
          (b.proBetti ℤ_[2] 2 ((p₀.trans (g i)).trans (g j))).coeff -
            (b.proBetti ℤ_[2] 2 (p₀.trans (g i))).coeff -
            (b.proBetti ℤ_[2] 2 (p₀.trans (g j))).coeff + u.coeff := by
      rw [hw_eq]; rfl
    conv_lhs =>
      rw [hcoeff_eq, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sub,
        hact_pg2 i j, hact_pg i, hact_pg j, hact_u]
    funext w
    rcases w with ⟨l, hl⟩
    rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨d, l'⟩⟩⟩
    · simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Series.coeff_eq, Series.mul_apply_nil,
        hv0, hh0, Series.W_apply]
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Series.coeff_eq,
        twords2_mul_word1, Series.mul_apply_nil, hv0, hh0, hh1, Series.W_apply]
      cases a <;> cases i <;> cases j <;> simp [hv0, hh0] <;> ring
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Series.coeff_eq,
        twords2_mul_word2, twords2_mul_word1, Series.mul_apply_nil, hv0, hh0, hh1, Series.W_apply]
      cases a <;> cases c <;> cases i <;> cases j <;> simp [hv0, hh0] <;> ring
    · simp at hl
  have hcol_W (w j : Word Bool 2) :
      M w j = (M *ᵥ (Series.W j.val : TWords ℤ_[2] Bool 2).coeff) w := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [Series.coeff_eq, Series.W_apply]
    · intro k _ hkj
      have hne : k.val ≠ j.val := fun h => hkj (BWord.ext h)
      simp [Series.coeff_eq, Series.W_apply, hne.symm]
    · simp
  have hcol2 (j : Word Bool 2) (hj : j.val.length = 2) (w : Word Bool 2) :
      M w j = if w = j then χ ^ 2 else 0 := by
    rcases j with ⟨l, hl⟩
    rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨d, l'⟩⟩⟩
    · simp at hj
    · simp at hj
    · have hcw := hcol_W w ⟨[a, c], hl⟩
      rw [hcw, hM_W2 a c]
      simp only [Pi.smul_apply, smul_eq_mul, Series.coeff_eq, Series.W_apply]
      by_cases hwj : w = ⟨[a, c], hl⟩
      · subst hwj; simp
      · have hne : w.val ≠ [a, c] := fun h => hwj (BWord.ext h)
        simp [hwj, hne.symm]
    · simp at hl
  have hM_W1 (i : Bool) (w : Word Bool 2) (hw : w.val.length ≤ 1) :
      (M *ᵥ (Series.W [i] : TWords ℤ_[2] Bool 2).coeff) w =
        if w.val = [i] then χ else 0 := by
    let r : TWords ℤ_[2] Bool 2 :=
      ∑ b : Bool, u [b] • (Series.W [i, b] : TWords ℤ_[2] Bool 2)
    have hW1_eq : (Series.W [i] : TWords ℤ_[2] Bool 2) =
        b.proBetti ℤ_[2] 2 (p₀.trans (g i)) - u - r := by
      rw [hpg i]
      ext l hl
      rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨d, l'⟩⟩⟩
      · simp [r, hu0, Series.one_apply, Series.X_apply, Series.W_apply]
      · simp only [r, Series.sub_apply, Series.sum_apply, Series.smul_apply, smul_eq_mul,
          twords2_mul_word1, Series.mul_apply_nil, Series.one_apply, Series.X_apply, Series.W_apply]
        simp [hu0, eq_comm]
      · simp only [r, Series.sub_apply, Series.sum_apply, Series.smul_apply, smul_eq_mul,
          twords2_mul_word2, twords2_mul_word1, Series.mul_apply_nil, Series.one_apply,
          Series.X_apply, Series.W_apply, Fintype.sum_bool]
        cases eq_or_ne a i with
        | inl hai => subst hai; cases c <;> simp [hu0] <;> ring
        | inr hai =>
          have hne1 : [a, c] ≠ [i, true] := by simp [hai]
          have hne2 : [a, c] ≠ [i, false] := by simp [hai]
          simp [hai, Ne.symm hai, hne1, hne2]
      · simp at hl
    have hcoeff1 : (Series.W [i] : TWords ℤ_[2] Bool 2).coeff =
        (b.proBetti ℤ_[2] 2 (p₀.trans (g i))).coeff - u.coeff -
          ∑ b : Bool, u [b] • (Series.W [i, b] : TWords ℤ_[2] Bool 2).coeff := by
      rw [hW1_eq]; rfl
    rw [hcoeff1, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sum]
    have hr_w : (∑ b : Bool, M *ᵥ (u [b] • (Series.W [i, b] : TWords ℤ_[2] Bool 2).coeff)) w = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Matrix.mulVec_smul, Pi.smul_apply, hM_W2 i b, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Series.coeff_eq, Series.W_apply]
      have hne : [i, b] ≠ w.val := fun heq => by rw [← heq] at hw; simp at hw
      simp [hne]
    rw [Pi.sub_apply, Pi.sub_apply, hr_w, sub_zero, hact_pg i, hact_u]
    rcases w with ⟨l, hl⟩
    rcases l with _ | ⟨a, _ | ⟨c, l'⟩⟩
    · simp [Series.coeff_eq, Series.mul_apply_nil, hh0, hv0]
    · simp only [Series.coeff_eq, twords2_mul_word1, hh0, hv0, hh1, mul_one, one_mul, add_sub_cancel_right]
      simp [List.cons.injEq]
    · simp at hw
  have hcol1 (j : Word Bool 2) (hj : j.val.length = 1) (w : Word Bool 2) (hw : w.val.length ≤ 1) :
      M w j = if w = j then χ else 0 := by
    rcases j with ⟨l, hl⟩
    rcases l with _ | ⟨i, _ | ⟨c, l'⟩⟩
    · simp at hj
    · rw [hcol_W w ⟨[i], hl⟩, hM_W1 i w hw]
      by_cases hwj : w = ⟨[i], hl⟩
      · subst hwj; simp
      · have hne : w.val ≠ [i] := fun h => hwj (BWord.ext h)
        simp [hwj, hne]
    · simp at hj
  have hcol00 (j : Word Bool 2) (hj : j.val.length = 0) : M j j = 1 := by
    rcases j with ⟨l, hl⟩
    cases l with
    | nil =>
      let r1 : TWords ℤ_[2] Bool 2 :=
        ∑ k : Bool, u [k] • (Series.W [k] : TWords ℤ_[2] Bool 2)
      let r2 : TWords ℤ_[2] Bool 2 :=
        ∑ a : Bool, ∑ b : Bool, u [a, b] • (Series.W [a, b] : TWords ℤ_[2] Bool 2)
      have hW0_eq : (Series.W [] : TWords ℤ_[2] Bool 2) = u - r1 - r2 := by
        ext l hl'
        rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨d, l'⟩⟩⟩
        · simp [r1, r2, hu0, Series.W_apply]
        · simp only [r1, r2, Series.sub_apply, Series.sum_apply, Series.smul_apply, smul_eq_mul,
            Series.W_apply, Fintype.sum_bool]
          cases a <;> simp <;> ring
        · simp only [r1, r2, Series.sub_apply, Series.sum_apply, Series.smul_apply, smul_eq_mul,
            Series.W_apply, Fintype.sum_bool]
          cases a <;> cases c <;> simp <;> ring
        · simp at hl'
      have hcoeff0 : (Series.W [] : TWords ℤ_[2] Bool 2).coeff =
          u.coeff - (∑ k : Bool, u [k] • (Series.W [k] : TWords ℤ_[2] Bool 2).coeff) -
            (∑ a : Bool, ∑ b : Bool, u [a, b] • (Series.W [a, b] : TWords ℤ_[2] Bool 2).coeff) := by
        rw [hW0_eq]; rfl
      rw [hcol_W ⟨[], hl⟩ ⟨[], hl⟩, hcoeff0, Matrix.mulVec_sub, Matrix.mulVec_sub,
        Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_sum]
      have hw0 : (⟨[], hl⟩ : Word Bool 2).val.length ≤ 1 := by simp
      have hr1_0 : (∑ k : Bool, M *ᵥ (u [k] • (Series.W [k] : TWords ℤ_[2] Bool 2).coeff))
          ⟨[], hl⟩ = 0 := by
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Matrix.mulVec_smul, Pi.smul_apply, hM_W1 k ⟨[], hl⟩ hw0]
        simp
      have hr2_0 : (∑ a : Bool, ∑ b : Bool,
          M *ᵥ (u [a, b] • (Series.W [a, b] : TWords ℤ_[2] Bool 2).coeff)) ⟨[], hl⟩ = 0 := by
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [Matrix.mulVec_smul, Pi.smul_apply, hM_W2 a b, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          Series.coeff_eq, Series.W_apply]
        simp
      rw [Pi.sub_apply, Pi.sub_apply, hr1_0, hr2_0, sub_zero, sub_zero, hact_u, Series.coeff_eq,
        hv0]
    | cons _ _ => simp at hj
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hi2 : i.val.length ≤ 2 := i.isLe
    have hj2 : j.val.length ≤ 2 := j.isLe
    change M i j = 0
    rcases Nat.eq_or_lt_of_le hj2 with hj2 | hj1
    · rw [hcol2 j hj2 i]
      have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
      simp [hne]
    · have hj1' : j.val.length = 1 := by omega
      have hi1 : i.val.length ≤ 1 := by omega
      rw [hcol1 j hj1' i hi1]
      have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
      simp [hne]
  · intro i
    have hi2 : i.val.length ≤ 2 := i.isLe
    change M i i = _
    rcases eq_or_ne i.val.length 0 with h0 | h0
    · simp only [h0, ↓reduceIte]; exact hcol00 i h0
    · rcases eq_or_ne i.val.length 1 with h1 | h1
      · simp only [h1, ↓reduceIte]; exact (hcol1 i h1 i (by omega)).trans (by simp [χ])
      · have h2 : i.val.length = 2 := by omega
        simp only [show i.val.length ≠ 0 from h0, show i.val.length ≠ 1 from h1, ↓reduceIte]
        exact (hcol2 i h2 i).trans (by simp [χ])
  · intro i j heq hne
    have hj2 : j.val.length ≤ 2 := j.isLe
    change M i j = 0
    rcases eq_or_ne j.val.length 0 with h0 | h0
    · exact absurd (BWord.ext ((List.eq_nil_of_length_eq_zero (heq.trans h0)).trans
        (List.eq_nil_of_length_eq_zero h0).symm)) hne
    · rcases eq_or_ne j.val.length 1 with h1 | h1
      · rw [hcol1 j h1 i (by omega)]; simp [hne]
      · have h2 : j.val.length = 2 := by omega
        rw [hcol2 j h2 i]; simp [hne]

end PoleLine2Adic

/-! ## Pure ring-theoretic Weight-(1,2) Matrix Annihilator -/

section BlockAnnihilator

open Matrix

lemma isBlockLowerTri_diag_at {R : Type*} [CommRing R]
    {M : Matrix (Word Bool 2) (Word Bool 2) R} {d₀ d₁ d₂ : R}
    (h : IsBlockLowerTri M d₀ d₁ d₂) {i : Word Bool 2} :
    (i.val.length = 0 → M i i = d₀) ∧
    (i.val.length = 1 → M i i = d₁) ∧
    (i.val.length = 2 → M i i = d₂) := by
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · have := h.2.1 i; simp [h0] at this; exact this
  · have := h.2.1 i; simp [h1] at this; exact this
  · have := h.2.1 i; simp [h2] at this; exact this

lemma isBlockLowerTri_mul {R : Type*} [CommRing R]
    {M N : Matrix (Word Bool 2) (Word Bool 2) R} {d₀ d₁ d₂ e₀ e₁ e₂ : R}
    (hM : IsBlockLowerTri M d₀ d₁ d₂) (hN : IsBlockLowerTri N e₀ e₁ e₂) :
    IsBlockLowerTri (M * N) (d₀ * e₀) (d₁ * e₁) (d₂ * e₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge i.val.length k.val.length with hik | hik
    · rw [hM.1 i k hik, zero_mul]
    · rw [hN.1 k j (lt_of_le_of_lt hik hij), mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · have hMii := isBlockLowerTri_diag_at hM (i := i)
      have hNii := isBlockLowerTri_diag_at hN (i := i)
      have hi2 : i.val.length ≤ 2 := i.isLe
      rcases eq_or_ne i.val.length 0 with h0 | h0
      · simp [h0, hMii.1 h0, hNii.1 h0]
      · rcases eq_or_ne i.val.length 1 with h1 | h1
        · simp [h0, h1, hMii.2.1 h1, hNii.2.1 h1]
        · have h2 : i.val.length = 2 := by omega
          simp [h0, h1, hMii.2.2 h2, hNii.2.2 h2]
    · intro k _ hki
      by_cases hlen1 : i.val.length < k.val.length
      · rw [hM.1 i k hlen1, zero_mul]
      · by_cases hlen2 : k.val.length < i.val.length
        · rw [hN.1 k i hlen2, mul_zero]
        · rw [hM.2.2 i k (by omega) hki.symm, zero_mul]
    · simp
  · intro i j heq hne
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst k; rw [hN.2.2 i j heq hne, mul_zero]
    · rcases lt_or_ge i.val.length k.val.length with hik | hik
      · rw [hM.1 i k hik, zero_mul]
      · by_cases hk : k.val.length = i.val.length
        · rw [hM.2.2 i k hk.symm (Ne.symm hki), zero_mul]
        · rw [hN.1 k j (by omega), mul_zero]

lemma isBlockLowerTri_mul_off10 {R : Type*} [CommRing R]
    {M N : Matrix (Word Bool 2) (Word Bool 2) R} {d₀ d₁ d₂ e₀ e₁ e₂ : R}
    (hM : IsBlockLowerTri M d₀ d₁ d₂) (hN : IsBlockLowerTri N e₀ e₁ e₂)
    {i j : Word Bool 2} (hi : i.val.length = 1) (hj : j.val.length = 0) :
    (M * N) i j = M i j * e₀ + d₁ * N i j := by
  rw [Matrix.mul_apply]
  have hsum : ∀ k : Word Bool 2, k ≠ j → k ≠ i → M i k * N k j = 0 := by
    intro k hkj hki
    have hk2 : k.val.length ≤ 2 := k.isLe
    rcases eq_or_ne k.val.length 0 with h0 | h0
    · rw [hN.2.2 k j (h0.trans hj.symm) hkj, mul_zero]
    · rcases eq_or_ne k.val.length 1 with h1 | h1
      · rw [hM.2.2 i k (hi.trans h1.symm) hki.symm, zero_mul]
      · rw [hM.1 i k (by omega), zero_mul]
  have hij : i ≠ j := fun h => by rw [h, hj] at hi; simp at hi
  calc ∑ k : Word Bool 2, M i k * N k j
      = ∑ k ∈ ({j, i} : Finset (Word Bool 2)), M i k * N k j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hsum k hk.1 hk.2
    _ = M i j * N j j + M i i * N i j := Finset.sum_pair hij.symm
    _ = M i j * e₀ + d₁ * N i j := by
        rw [(isBlockLowerTri_diag_at hN).1 hj, (isBlockLowerTri_diag_at hM).2.1 hi]

lemma isBlockLowerTri_mul_off21 {R : Type*} [CommRing R]
    {M N : Matrix (Word Bool 2) (Word Bool 2) R} {d₀ d₁ d₂ e₀ e₁ e₂ : R}
    (hM : IsBlockLowerTri M d₀ d₁ d₂) (hN : IsBlockLowerTri N e₀ e₁ e₂)
    {i j : Word Bool 2} (hi : i.val.length = 2) (hj : j.val.length = 1) :
    (M * N) i j = M i j * e₁ + d₂ * N i j := by
  rw [Matrix.mul_apply]
  have hsum : ∀ k : Word Bool 2, k ≠ j → k ≠ i → M i k * N k j = 0 := by
    intro k hkj hki
    have hk2 : k.val.length ≤ 2 := k.isLe
    rcases eq_or_ne k.val.length 0 with h0 | h0
    · rw [hN.1 k j (by omega), mul_zero]
    · rcases eq_or_ne k.val.length 1 with h1 | h1
      · rw [hN.2.2 k j (h1.trans hj.symm) hkj, mul_zero]
      · rw [hM.2.2 i k (by omega) hki.symm, zero_mul]
  have hij : i ≠ j := fun h => by rw [h, hj] at hi; simp at hi
  calc ∑ k : Word Bool 2, M i k * N k j
      = ∑ k ∈ ({j, i} : Finset (Word Bool 2)), M i k * N k j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hsum k hk.1 hk.2
    _ = M i j * N j j + M i i * N i j := Finset.sum_pair hij.symm
    _ = M i j * e₁ + d₂ * N i j := by
        rw [(isBlockLowerTri_diag_at hN).2.1 hj, (isBlockLowerTri_diag_at hM).2.2 hi]

lemma isBlockLowerTri_mul_off20_zeroMid {R : Type*} [CommRing R]
    {M N : Matrix (Word Bool 2) (Word Bool 2) R} {d₀ d₁ d₂ e₀ e₁ e₂ : R}
    (hM : IsBlockLowerTri M d₀ d₁ d₂) (hN : IsBlockLowerTri N e₀ e₁ e₂)
    {i j : Word Bool 2} (hi : i.val.length = 2) (hj : j.val.length = 0)
    (hmid : ∀ k : Word Bool 2, k.val.length = 1 → M i k = 0 ∨ N k j = 0) :
    (M * N) i j = M i j * e₀ + d₂ * N i j := by
  rw [Matrix.mul_apply]
  have hsum : ∀ k : Word Bool 2, k ≠ j → k ≠ i → M i k * N k j = 0 := by
    intro k hkj hki
    have hk2 : k.val.length ≤ 2 := k.isLe
    rcases eq_or_ne k.val.length 0 with h0 | h0
    · rw [hN.2.2 k j (h0.trans hj.symm) hkj, mul_zero]
    · rcases eq_or_ne k.val.length 1 with h1 | h1
      · rcases hmid k h1 with hM0 | hN0
        · rw [hM0, zero_mul]
        · rw [hN0, mul_zero]
      · rw [hM.2.2 i k (by omega) hki.symm, zero_mul]
  have hij : i ≠ j := fun h => by rw [h, hj] at hi; simp at hi
  calc ∑ k : Word Bool 2, M i k * N k j
      = ∑ k ∈ ({j, i} : Finset (Word Bool 2)), M i k * N k j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hsum k hk.1 hk.2
    _ = M i j * N j j + M i i * N i j := Finset.sum_pair hij.symm
    _ = M i j * e₀ + d₂ * N i j := by
        rw [(isBlockLowerTri_diag_at hN).1 hj, (isBlockLowerTri_diag_at hM).2.2 hi]

lemma isBlockLowerTri_inv {R : Type*} [CommRing R]
    (M : GL (Word Bool 2) R) {d₀ d₁ d₂ : R}
    (hM : IsBlockLowerTri M.val d₀ d₁ d₂)
    (hd₀ : IsUnit d₀) (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂)
    {e₀ e₁ e₂ : R} (he₀ : d₀ * e₀ = 1) (he₁ : d₁ * e₁ = 1) (he₂ : d₂ * e₂ = 1) :
    IsBlockLowerTri (M⁻¹).val e₀ e₁ e₂ := by
  have hinv : M.val * (M⁻¹).val = 1 := by
    change (M * M⁻¹).val = 1
    rw [mul_inv_cancel, Units.val_one]
  let N := (M⁻¹).val
  have hN (a b : Word Bool 2) : (M.val * N) a b = if a = b then 1 else 0 := by
    have := congrArg (fun X : Matrix (Word Bool 2) (Word Bool 2) R => X a b) hinv
    rw [Matrix.one_apply] at this
    exact this
  -- Prove row-by-row from length 0, 1, 2 for N a b:
  -- Step 1: length 0 rows: M.val has row 0 = (d₀, 0, ..., 0)
  have row0 (k b : Word Bool 2) (hk : k.val.length = 0) :
      d₀ * N k b = if k = b then 1 else 0 := by
    have eq1 := hN k b
    rw [Matrix.mul_apply, Finset.sum_eq_single k] at eq1
    · rw [(isBlockLowerTri_diag_at hM).1 hk] at eq1; exact eq1
    · intro c _ hck
      by_cases hc0 : c.val.length = 0
      · rw [hM.2.2 k c (hk.trans hc0.symm) hck.symm, zero_mul]
      · rw [hM.1 k c (by omega), zero_mul]
    · simp
  have N0 (k b : Word Bool 2) (hk : k.val.length = 0) :
      (M⁻¹).val k b = if k = b then e₀ else 0 := by
    have r0 := row0 k b hk
    apply hd₀.mul_left_cancel
    change d₀ * N k b = _
    rw [r0]
    split_ifs <;> simp [he₀]
  -- Step 2: length 1 rows (against length 1 or 2 column b)
  have row1_ge1 (k b : Word Bool 2) (hk : k.val.length = 1) (hb : 1 ≤ b.val.length) :
      d₁ * N k b = if k = b then 1 else 0 := by
    have eq1 := hN k b
    rw [Matrix.mul_apply, Finset.sum_eq_single k] at eq1
    · rw [(isBlockLowerTri_diag_at hM).2.1 hk] at eq1; exact eq1
    · intro c _ hck
      have hc2 : c.val.length ≤ 2 := c.isLe
      rcases eq_or_ne c.val.length 0 with hc0 | hc0
      · have hcb : c ≠ b := fun h => by subst h; omega
        change M.val k c * (M⁻¹).val c b = 0
        rw [N0 c b hc0, ite_eq_right_iff.mpr (fun h => absurd h hcb), mul_zero]
      · rcases eq_or_ne c.val.length 1 with hc1 | hc1
        · rw [hM.2.2 k c (hk.trans hc1.symm) hck.symm, zero_mul]
        · rw [hM.1 k c (by omega), zero_mul]
    · simp
  have N1_ge1 (k b : Word Bool 2) (hk : k.val.length = 1) (hb : 1 ≤ b.val.length) :
      (M⁻¹).val k b = if k = b then e₁ else 0 := by
    have r1 := row1_ge1 k b hk hb
    apply hd₁.mul_left_cancel
    change d₁ * N k b = _
    rw [r1]
    split_ifs <;> simp [he₁]
  -- Step 3: length 2 rows (against length 2 column b)
  have row2_2 (k b : Word Bool 2) (hk : k.val.length = 2) (hb : b.val.length = 2) :
      d₂ * N k b = if k = b then 1 else 0 := by
    have eq1 := hN k b
    rw [Matrix.mul_apply, Finset.sum_eq_single k] at eq1
    · rw [(isBlockLowerTri_diag_at hM).2.2 hk] at eq1; exact eq1
    · intro c _ hck
      have hc2 : c.val.length ≤ 2 := c.isLe
      rcases eq_or_ne c.val.length 0 with hc0 | hc0
      · have hcb : c ≠ b := fun h => by subst h; omega
        change M.val k c * (M⁻¹).val c b = 0
        rw [N0 c b hc0, ite_eq_right_iff.mpr (fun h => absurd h hcb), mul_zero]
      · rcases eq_or_ne c.val.length 1 with hc1 | hc1
        · have hcb : c ≠ b := fun h => by subst h; omega
          change M.val k c * (M⁻¹).val c b = 0
          rw [N1_ge1 c b hc1 (by omega), ite_eq_right_iff.mpr (fun h => absurd h hcb), mul_zero]
        · rw [hM.2.2 k c (by omega) hck.symm, zero_mul]
    · simp
  have N2_2 (k b : Word Bool 2) (hk : k.val.length = 2) (hb : b.val.length = 2) :
      (M⁻¹).val k b = if k = b then e₂ else 0 := by
    have r2 := row2_2 k b hk hb
    apply hd₂.mul_left_cancel
    change d₂ * N k b = _
    rw [r2]
    split_ifs <;> simp [he₂]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
    have hj2 : j.val.length ≤ 2 := j.isLe
    rcases eq_or_ne i.val.length 0 with h0 | h0
    · rw [N0 i j h0, ite_eq_right_iff.mpr (fun h => absurd h hne)]
    · have hi1 : i.val.length = 1 := by omega
      rw [N1_ge1 i j hi1 (by omega), ite_eq_right_iff.mpr (fun h => absurd h hne)]
  · intro i
    have hi2 : i.val.length ≤ 2 := i.isLe
    rcases eq_or_ne i.val.length 0 with h0 | h0
    · simp only [h0, ↓reduceIte]; exact (N0 i i h0).trans (by simp)
    · rcases eq_or_ne i.val.length 1 with h1 | h1
      · simp only [show i.val.length ≠ 0 from h0, h1, ↓reduceIte]; exact (N1_ge1 i i h1 (by omega)).trans (by simp)
      · have h2 : i.val.length = 2 := by omega
        simp only [show i.val.length ≠ 0 from h0, show i.val.length ≠ 1 from h1, ↓reduceIte]
        exact (N2_2 i i h2 h2).trans (by simp)
  · intro i j heq hne
    have hj2 : j.val.length ≤ 2 := j.isLe
    rcases eq_or_ne i.val.length 0 with h0 | h0
    · rw [N0 i j h0, ite_eq_right_iff.mpr (fun h => absurd h hne)]
    · rcases eq_or_ne i.val.length 1 with h1 | h1
      · rw [N1_ge1 i j h1 (by omega), ite_eq_right_iff.mpr (fun h => absurd h hne)]
      · have h2 : i.val.length = 2 := by omega
        rw [N2_2 i j h2 (heq.symm.trans h2), ite_eq_right_iff.mpr (fun h => absurd h hne)]

lemma isBlockLowerTri_unipotent_inv {R : Type*} [CommRing R]
    (S : GL (Word Bool 2) R) (hS : IsBlockLowerTri S.val 1 1 1) :
    IsBlockLowerTri (S⁻¹).val 1 1 1 ∧
      (∀ i j, i.val.length = 1 → j.val.length = 0 → (S⁻¹).val i j = -S.val i j) ∧
      (∀ i j, i.val.length = 2 → j.val.length = 1 → (S⁻¹).val i j = -S.val i j) := by
  have hSinv := isBlockLowerTri_inv S hS isUnit_one isUnit_one isUnit_one (mul_one 1) (mul_one 1) (mul_one 1)
  have hmul : S.val * (S⁻¹).val = 1 := by change (S * S⁻¹).val = 1; simp
  refine ⟨hSinv, fun i j hi hj => ?_, fun i j hi hj => ?_⟩
  · have he := congrArg (fun X : Matrix (Word Bool 2) (Word Bool 2) R => X i j) hmul
    rw [isBlockLowerTri_mul_off10 hS hSinv hi hj] at he
    have hij : i ≠ j := fun h => by rw [h, hj] at hi; simp at hi
    simp only [Matrix.one_apply, hij, ↓reduceIte, mul_one, one_mul] at he
    exact eq_neg_of_add_eq_zero_right he
  · have he := congrArg (fun X : Matrix (Word Bool 2) (Word Bool 2) R => X i j) hmul
    rw [isBlockLowerTri_mul_off21 hS hSinv hi hj] at he
    have hij : i ≠ j := fun h => by rw [h, hj] at hi; simp at hi
    simp only [Matrix.one_apply, hij, ↓reduceIte, mul_one, one_mul] at he
    exact eq_neg_of_add_eq_zero_right he

lemma isBlockLowerTri_unipotent_inv_pow {R : Type*} [CommRing R]
    (S : GL (Word Bool 2) R) (hS : IsBlockLowerTri S.val 1 1 1) (m : ℕ) :
    IsBlockLowerTri ((S⁻¹) ^ m).val 1 1 1 ∧
      (∀ i j, i.val.length = 1 → j.val.length = 0 → ((S⁻¹) ^ m).val i j = -(m : R) * S.val i j) ∧
      (∀ i j, i.val.length = 2 → j.val.length = 1 → ((S⁻¹) ^ m).val i j = -(m : R) * S.val i j) := by
  obtain ⟨hSinv, h10, h21⟩ := isBlockLowerTri_unipotent_inv S hS
  induction m with
  | zero =>
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j hij
      have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
      simp [Matrix.one_apply, hne]
    · intro i; simp [Matrix.one_apply]
    · intro i j _ hne; simp [Matrix.one_apply, hne]
    · intro i j hi hj
      have hij : i ≠ j := fun h => by rw [h, hj] at hi; simp at hi
      simp [Matrix.one_apply, hij]
    · intro i j hi hj
      have hij : i ≠ j := fun h => by rw [h, hj] at hi; simp at hi
      simp [Matrix.one_apply, hij]
  | succ k ih =>
    rcases ih with ⟨hpow, ih10, ih21⟩
    rw [pow_succ, Units.val_mul]
    refine ⟨by simpa using isBlockLowerTri_mul hpow hSinv, fun i j hi hj => ?_, fun i j hi hj => ?_⟩
    · rw [isBlockLowerTri_mul_off10 hpow hSinv hi hj, ih10 i j hi hj, h10 i j hi hj]
      push_cast; ring
    · rw [isBlockLowerTri_mul_off21 hpow hSinv hi hj, ih21 i j hi hj, h21 i j hi hj]
      push_cast; ring

theorem isBlockLowerTri_eq_one {R : Type*} [CommRing R]
    (M : GL (Word Bool 2) R) (hM : IsBlockLowerTri M.val 1 1 1)
    (h10 : ∀ i j, i.val.length = 1 → j.val.length = 0 → M.val i j = 0)
    (h21 : ∀ i j, i.val.length = 2 → j.val.length = 1 → M.val i j = 0)
    (h20 : ∀ i j, i.val.length = 2 → j.val.length = 0 → M.val i j = 0) :
    M = 1 := by
  apply Units.ext
  ext i j
  simp only [Units.val_one, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hdiag := isBlockLowerTri_diag_at hM (i := i)
    have hi2 : i.val.length ≤ 2 := i.isLe
    rcases eq_or_ne i.val.length 0 with h0 | h0
    · simp [hdiag.1 h0]
    · rcases eq_or_ne i.val.length 1 with h1 | h1
      · simp [hdiag.2.1 h1]
      · simp [hdiag.2.2 (by omega)]
  · simp only [hij, ↓reduceIte]
    by_cases heq : i.val.length = j.val.length
    · exact hM.2.2 i j heq hij
    · rcases lt_or_gt_of_ne heq with hlt | _
      · exact hM.1 i j hlt
      · have hi2 : i.val.length ≤ 2 := i.isLe
        rcases eq_or_ne i.val.length 1 with h1 | h1
        · exact h10 i j h1 (by omega)
        · have hi2' : i.val.length = 2 := by omega
          rcases eq_or_ne j.val.length 1 with hj1 | _
          · exact h21 i j hi2' hj1
          · exact h20 i j hi2' (by omega)

theorem block_annihilate {R : Type*} [CommRing R]
    (G0 S : GL (Word Bool 2) R) (lam : ℕ)
    (hlam : IsUnit (lam : R))
    (hG : IsBlockLowerTri G0.val 1 (lam : R) ((lam : R) ^ 2))
    (hS : IsBlockLowerTri S.val 1 1 1) :
    let S1 : GL (Word Bool 2) R := G0 * S * G0⁻¹ * (S⁻¹) ^ lam
    let S2 : GL (Word Bool 2) R := G0 * S1 * G0⁻¹ * (S1⁻¹) ^ (lam ^ 2)
    S2 = 1 := by
  intro S1 S2
  let e1 : R := (hlam.unit⁻¹ : Rˣ)
  have he1 : (lam : R) * e1 = 1 := hlam.mul_val_inv
  have hlam2 : IsUnit ((lam : R) ^ 2) := hlam.pow 2
  let e2 : R := (hlam2.unit⁻¹ : Rˣ)
  have he2 : (lam : R) ^ 2 * e2 = 1 := hlam2.mul_val_inv
  have hGinv : IsBlockLowerTri (G0⁻¹).val 1 e1 e2 :=
    isBlockLowerTri_inv G0 hG isUnit_one hlam hlam2 (mul_one 1) he1 he2
  -- First layer: S_conj = G0 * S * G0^{-1}
  let Sconj : GL (Word Bool 2) R := G0 * S * G0⁻¹
  have hSconj_tri : IsBlockLowerTri Sconj.val 1 1 1 := by
    have h1 := isBlockLowerTri_mul hG hS
    have h2 := isBlockLowerTri_mul h1 hGinv
    simpa [Sconj, Units.val_mul, he1, he2, mul_one, one_mul] using h2
  have hSconj_G0 : Sconj.val * G0.val = G0.val * S.val := by
    change (Sconj * G0).val = (G0 * S).val
    simp [Sconj, mul_assoc]
  have hSconj10 {i j} (hi : i.val.length = 1) (hj : j.val.length = 0) :
      Sconj.val i j = (lam : R) * S.val i j := by
    have he := congrArg (fun X : Matrix (Word Bool 2) (Word Bool 2) R => X i j) hSconj_G0
    rw [isBlockLowerTri_mul_off10 hSconj_tri hG hi hj, isBlockLowerTri_mul_off10 hG hS hi hj] at he
    linear_combination he
  have hSconj21 {i j} (hi : i.val.length = 2) (hj : j.val.length = 1) :
      Sconj.val i j = (lam : R) * S.val i j := by
    have he := congrArg (fun X : Matrix (Word Bool 2) (Word Bool 2) R => X i j) hSconj_G0
    rw [isBlockLowerTri_mul_off21 hSconj_tri hG hi hj, isBlockLowerTri_mul_off21 hG hS hi hj] at he
    have he' : Sconj.val i j * (lam : R) = (lam : R) * S.val i j * (lam : R) := by
      linear_combination he
    exact hlam.mul_right_cancel he'
  -- Compute S1 = Sconj * (S^{-1})^lam
  obtain ⟨hSinv_pow, hSinv10, hSinv21⟩ := isBlockLowerTri_unipotent_inv_pow S hS lam
  have hS1_tri : IsBlockLowerTri S1.val 1 1 1 := by
    simpa [S1, Sconj, Units.val_mul] using isBlockLowerTri_mul hSconj_tri hSinv_pow
  have hS1_10 (i j : Word Bool 2) (hi : i.val.length = 1) (hj : j.val.length = 0) :
      S1.val i j = 0 := by
    change (Sconj.val * ((S⁻¹) ^ lam).val) i j = 0
    rw [isBlockLowerTri_mul_off10 hSconj_tri hSinv_pow hi hj, hSconj10 hi hj, hSinv10 i j hi hj]
    ring
  have hS1_21 (i j : Word Bool 2) (hi : i.val.length = 2) (hj : j.val.length = 1) :
      S1.val i j = 0 := by
    change (Sconj.val * ((S⁻¹) ^ lam).val) i j = 0
    rw [isBlockLowerTri_mul_off21 hSconj_tri hSinv_pow hi hj, hSconj21 hi hj, hSinv21 i j hi hj]
    ring
  -- Second layer: S1_conj = G0 * S1 * G0^{-1}
  let S1conj : GL (Word Bool 2) R := G0 * S1 * G0⁻¹
  have hS1conj_tri : IsBlockLowerTri S1conj.val 1 1 1 := by
    have h1 := isBlockLowerTri_mul hG hS1_tri
    have h2 := isBlockLowerTri_mul h1 hGinv
    simpa [S1conj, Units.val_mul, he1, he2, mul_one, one_mul] using h2
  have hS1conj_G0 : S1conj.val * G0.val = G0.val * S1.val := by
    change (S1conj * G0).val = (G0 * S1).val
    simp [S1conj, mul_assoc]
  have hS1conj_10 (i j : Word Bool 2) (hi : i.val.length = 1) (hj : j.val.length = 0) :
      S1conj.val i j = 0 := by
    have he := congrArg (fun X : Matrix (Word Bool 2) (Word Bool 2) R => X i j) hS1conj_G0
    rw [isBlockLowerTri_mul_off10 hS1conj_tri hG hi hj,
      isBlockLowerTri_mul_off10 hG hS1_tri hi hj, hS1_10 i j hi hj] at he
    linear_combination he
  have hS1conj_21 (i j : Word Bool 2) (hi : i.val.length = 2) (hj : j.val.length = 1) :
      S1conj.val i j = 0 := by
    have he := congrArg (fun X : Matrix (Word Bool 2) (Word Bool 2) R => X i j) hS1conj_G0
    rw [isBlockLowerTri_mul_off21 hS1conj_tri hG hi hj,
      isBlockLowerTri_mul_off21 hG hS1_tri hi hj, hS1_21 i j hi hj] at he
    have he' : S1conj.val i j * (lam : R) = 0 * (lam : R) := by linear_combination he
    exact hlam.mul_right_cancel he'
  have hS1conj_20 (i j : Word Bool 2) (hi : i.val.length = 2) (hj : j.val.length = 0) :
      S1conj.val i j = (lam : R) ^ 2 * S1.val i j := by
    have he := congrArg (fun X : Matrix (Word Bool 2) (Word Bool 2) R => X i j) hS1conj_G0
    rw [isBlockLowerTri_mul_off20_zeroMid hS1conj_tri hG hi hj
        (fun k hk => Or.inl (hS1conj_21 i k hi hk)),
      isBlockLowerTri_mul_off20_zeroMid hG hS1_tri hi hj
        (fun k hk => Or.inr (hS1_10 k j hk hj))] at he
    linear_combination he
  -- Power (S1^{-1})^(lam^2) also preserves B10 = 0, B21 = 0, and scales B20 by -(lam^2)
  have hS1inv_all (m : ℕ) :
      IsBlockLowerTri ((S1⁻¹ ^ m).val) 1 1 1 ∧
      (∀ i j, i.val.length = 1 → j.val.length = 0 → ((S1⁻¹ ^ m).val) i j = 0) ∧
      (∀ i j, i.val.length = 2 → j.val.length = 1 → ((S1⁻¹ ^ m).val) i j = 0) ∧
      (∀ i j, i.val.length = 2 → j.val.length = 0 → ((S1⁻¹ ^ m).val) i j = -(m : R) * S1.val i j) := by
    obtain ⟨hS1inv, h1inv10, h1inv21⟩ := isBlockLowerTri_unipotent_inv S1 hS1_tri
    have h1inv10' : ∀ i j, i.val.length = 1 → j.val.length = 0 → (S1⁻¹).val i j = 0 :=
      fun i j hi hj => by rw [h1inv10 i j hi hj, hS1_10 i j hi hj, neg_zero]
    have h1inv21' : ∀ i j, i.val.length = 2 → j.val.length = 1 → (S1⁻¹).val i j = 0 :=
      fun i j hi hj => by rw [h1inv21 i j hi hj, hS1_21 i j hi hj, neg_zero]
    have h1inv20' : ∀ i j, i.val.length = 2 → j.val.length = 0 → (S1⁻¹).val i j = -S1.val i j := by
      intro i j hi hj
      have hmul : S1.val * (S1⁻¹).val = 1 := by change (S1 * S1⁻¹).val = 1; simp
      have he := congrArg (fun X : Matrix (Word Bool 2) (Word Bool 2) R => X i j) hmul
      rw [isBlockLowerTri_mul_off20_zeroMid hS1_tri hS1inv hi hj
        (fun k hk => Or.inl (hS1_21 i k hi hk))] at he
      have hij : i ≠ j := fun h => by rw [h, hj] at hi; simp at hi
      simp only [Matrix.one_apply, hij, ↓reduceIte, mul_one, one_mul] at he
      exact eq_neg_of_add_eq_zero_right he
    induction m with
    | zero =>
      refine ⟨⟨fun i j hij => by simp [Matrix.one_apply, (show i ≠ j from fun h => by subst h; omega)],
        fun i => by simp [Matrix.one_apply], fun i j _ hne => by simp [Matrix.one_apply, hne]⟩,
        fun i j hi hj => by simp [Matrix.one_apply, (show i ≠ j from fun h => by rw [h, hj] at hi; simp at hi)],
        fun i j hi hj => by simp [Matrix.one_apply, (show i ≠ j from fun h => by rw [h, hj] at hi; simp at hi)],
        fun i j hi hj => by simp [Matrix.one_apply, (show i ≠ j from fun h => by rw [h, hj] at hi; simp at hi)]⟩
    | succ k ih =>
      rcases ih with ⟨htri, ih10, ih21, ih20⟩
      rw [pow_succ, Units.val_mul]
      refine ⟨by simpa using isBlockLowerTri_mul htri hS1inv,
        fun i j hi hj => by rw [isBlockLowerTri_mul_off10 htri hS1inv hi hj, ih10 i j hi hj, h1inv10' i j hi hj]; ring,
        fun i j hi hj => by rw [isBlockLowerTri_mul_off21 htri hS1inv hi hj, ih21 i j hi hj, h1inv21' i j hi hj]; ring,
        fun i j hi hj => by
          rw [isBlockLowerTri_mul_off20_zeroMid htri hS1inv hi hj (fun k hk => Or.inl (ih21 i k hi hk)),
            ih20 i j hi hj, h1inv20' i j hi hj]
          push_cast; ring⟩
  obtain ⟨hS1invpow, h1p10, h1p21, h1p20⟩ := hS1inv_all (lam ^ 2)
  have hS2_tri : IsBlockLowerTri S2.val 1 1 1 := by
    simpa [S2, S1conj, Units.val_mul] using isBlockLowerTri_mul hS1conj_tri hS1invpow
  refine isBlockLowerTri_eq_one S2 hS2_tri ?_ ?_ ?_
  · intro i j hi hj
    change (S1conj.val * ((S1⁻¹) ^ (lam ^ 2)).val) i j = 0
    rw [isBlockLowerTri_mul_off10 hS1conj_tri hS1invpow hi hj, hS1conj_10 i j hi hj, h1p10 i j hi hj]
    ring
  · intro i j hi hj
    change (S1conj.val * ((S1⁻¹) ^ (lam ^ 2)).val) i j = 0
    rw [isBlockLowerTri_mul_off21 hS1conj_tri hS1invpow hi hj, hS1conj_21 i j hi hj, h1p21 i j hi hj]
    ring
  · intro i j hi hj
    change (S1conj.val * ((S1⁻¹) ^ (lam ^ 2)).val) i j = 0
    rw [isBlockLowerTri_mul_off20_zeroMid hS1conj_tri hS1invpow hi hj
        (fun k hk => Or.inl (hS1conj_21 i k hi hk)),
      hS1conj_20 i j hi hj, h1p20 i j hi hj]
    push_cast; ring

end BlockAnnihilator

/-! ## Application to `Joint.V_joint` and `GK Gieseking.K0` -/

theorem pow_six_mem_GK_Gieseking (τ : GQ) : τ ^ 6 ∈ GK Gieseking.K0 := by
  refine ((qPart Gieseking.K0).mem_fixingSubgroup_iff (τ ^ 6)).mpr ?_
  let iq : qbar := ⟨Complex.I, Gieseking.isIntegral_I⟩
  have hiq_sq : iq ^ 2 = -1 := Subtype.ext Complex.I_sq
  have htau_i2 : (τ ^ 2) iq = iq := by
    have hpow : (τ iq) ^ 2 = iq ^ 2 := by rw [← map_pow, hiq_sq, map_neg, map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpow with h | h
    · change τ (τ iq) = iq; rw [h, h]
    · change τ (τ iq) = iq; rw [h, map_neg, h, neg_neg]
  have htau_i6 : (τ ^ 6) iq = iq := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul]
    change (τ ^ 2) ((τ ^ 2) ((τ ^ 2) iq)) = iq
    rw [htau_i2, htau_i2, htau_i2]
  let z9q : qbar := tateRoot 9
  have hz9_eq : (z9q : ℂ) = Gieseking.zeta9 := coe_tateRoot 9
  have htau_z9_step (g : GQ) :
      g z9q = tateChar 9 (modCyc 9 g).val := gal_tateRoot g 9
  have htau_z9_6 : (τ ^ 6) z9q = z9q := by
    rw [htau_z9_step, map_pow]
    have hmod : ∀ u : (ZMod 9)ˣ, u ^ 6 = 1 := by decide
    rw [hmod (modCyc 9 τ), Units.val_one, tateChar_one]
  let fixSub : IntermediateField ℚ qbar :=
    { carrier := {y : qbar | (τ ^ 6) y = y}
      zero_mem' := map_zero (τ ^ 6)
      one_mem' := map_one (τ ^ 6)
      add_mem' := fun {a b} ha hb => by
        change (τ ^ 6) (a + b) = a + b
        rw [map_add, ha, hb]
      mul_mem' := fun {a b} ha hb => by
        change (τ ^ 6) (a * b) = a * b
        rw [map_mul, ha, hb]
      inv_mem' := fun {a} ha => by
        change (τ ^ 6) a⁻¹ = a⁻¹
        rw [map_inv₀, ha]
      algebraMap_mem' := fun q => AlgHom.commutes (τ ^ 6).toAlgHom q }
  intro x hx
  have hxK0 : (x : ℂ) ∈ Gieseking.K0 := hx
  rw [Gieseking.K0] at hxK0
  let pre : IntermediateField ℚ ℂ := fixSub.map qbar.val
  have hle : IntermediateField.adjoin ℚ ({Complex.I, Gieseking.zeta9} : Set ℂ) ≤ pre := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨iq, htau_i6, rfl⟩
    · exact ⟨z9q, htau_z9_6, hz9_eq⟩
  obtain ⟨y, hy_fix, hy_eq⟩ := hle hxK0
  obtain rfl : y = x := Subtype.ext hy_eq
  exact hy_fix

lemma joint_galC_annihilate_of_tri
    {K L : IntermediateField ℚ ℂ} (hKL : K ≤ L)
    (V₁ : Drive.Vertex K (Word Bool 2)) (V₂ : Drive.Vertex L (Word Bool 2))
    (lam : ℕ) (hlam_unit : IsUnit (lam : ℤ_[2]))
    (g₀ s₀ : GK L)
    (h₁_tri : ∀ t : GK L, IsBlockLowerTri
      (Matrix.GeneralLinearGroup.map (ZHat.proj two) ((V₁.baseChange hKL).gal t)).val
      1 (cycQ 2 t.val).val ((cycQ 2 t.val).val ^ 2))
    (h₂_tri : ∀ t : GK L, IsBlockLowerTri
      (Matrix.GeneralLinearGroup.map (ZHat.proj two) (V₂.gal t)).val
      1 (cycQ 2 t.val).val ((cycQ 2 t.val).val ^ 2))
    (hg₀ : (cycQ 2 g₀.val).val = (lam : ℤ_[2]))
    (hs₀ : (cycQ 2 s₀.val).val = 1) :
    let s₁ : GK L := g₀ * s₀ * g₀⁻¹ * (s₀⁻¹) ^ lam
    let s₂ : GK L := g₀ * s₁ * g₀⁻¹ * (s₁⁻¹) ^ (lam ^ 2)
    ((V₁.baseChange hKL).sum V₂).galC two s₂ = 1 := by
  intro s₁ s₂
  let proj2 : GL (Word Bool 2) ZHat →* GL (Word Bool 2) ℤ_[2] :=
    Matrix.GeneralLinearGroup.map (ZHat.proj two)
  let φ₁ : GK L →* GL (Word Bool 2) ℤ_[2] := proj2.comp (V₁.baseChange hKL).gal
  let φ₂ : GK L →* GL (Word Bool 2) ℤ_[2] := proj2.comp V₂.gal
  have map_s2 {H : Type} [Group H] (f : GK L →* H) :
      f s₂ = f g₀ * (f g₀ * f s₀ * (f g₀)⁻¹ * ((f s₀)⁻¹) ^ lam) * (f g₀)⁻¹ *
        ((f g₀ * f s₀ * (f g₀)⁻¹ * ((f s₀)⁻¹) ^ lam)⁻¹) ^ (lam ^ 2) := by
    simp only [s₂, s₁, map_mul, map_inv, map_pow]
  have h₁_s2 : φ₁ s₂ = 1 := by
    have hG0 : IsBlockLowerTri (φ₁ g₀).val 1 (lam : ℤ_[2]) ((lam : ℤ_[2]) ^ 2) := by
      have ht := h₁_tri g₀
      rwa [hg₀] at ht
    have hS0 : IsBlockLowerTri (φ₁ s₀).val 1 1 1 := by
      have ht := h₁_tri s₀
      rw [hs₀, one_pow] at ht
      exact ht
    rw [map_s2 φ₁]
    exact block_annihilate (φ₁ g₀) (φ₁ s₀) lam hlam_unit hG0 hS0
  have h₂_s2 : φ₂ s₂ = 1 := by
    have hG0 : IsBlockLowerTri (φ₂ g₀).val 1 (lam : ℤ_[2]) ((lam : ℤ_[2]) ^ 2) := by
      have ht := h₂_tri g₀
      rwa [hg₀] at ht
    have hS0 : IsBlockLowerTri (φ₂ s₀).val 1 1 1 := by
      have ht := h₂_tri s₀
      rw [hs₀, one_pow] at ht
      exact ht
    rw [map_s2 φ₂]
    exact block_annihilate (φ₂ g₀) (φ₂ s₀) lam hlam_unit hG0 hS0
  have hgl : Matrix.GeneralLinearGroup.map (ZHat.proj two) (((V₁.baseChange hKL).sum V₂).gal s₂) = 1 := by
    rw [Drive.Vertex.sum_gal, Groups.map_glSum]
    change Groups.glSum (φ₁ s₂, φ₂ s₂) = 1
    rw [h₁_s2, h₂_s2]
    exact map_one Groups.glSum
  apply Units.ext
  ext i j
  rw [Drive.Vertex.galC_apply]
  simp only [Units.val_one, Matrix.one_apply, Matrix.GeneralLinearGroup.map_apply,
    RingHom.comp_apply]
  have hij : ZHat.proj two ((((V₁.baseChange hKL).sum V₂).gal s₂).val i j) =
      if i = j then 1 else 0 := by
    have hval := congrArg (fun M : GL (Word Bool 2 ⊕ Word Bool 2) ℤ_[2] => M.val i j) hgl
    simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply] using hval
  rw [hij]
  split_ifs <;> simp

private lemma baseChange_tri_2adic {K L : IntermediateField ℚ ℂ} (hKL : K ≤ L)
    (V : Drive.Vertex K (Word Bool 2))
    (hV : ∀ t : GK K, IsBlockLowerTri
      (Matrix.GeneralLinearGroup.map (ZHat.proj two) (V.gal t)).val
      1 (cycQ 2 t.val).val ((cycQ 2 t.val).val ^ 2))
    (t : GK L) :
    IsBlockLowerTri
      (Matrix.GeneralLinearGroup.map (ZHat.proj two) ((V.baseChange hKL).gal t)).val
      1 (cycQ 2 t.val).val ((cycQ 2 t.val).val ^ 2) := by
  rw [Drive.Vertex.baseChange_gal]
  exact hV (Subgroup.inclusion (GK_antitone hKL) t)

private lemma cat_tri_2adic (t : GK Gieseking.K0) :
    IsBlockLowerTri
      (Matrix.GeneralLinearGroup.map (ZHat.proj two)
        ((Catalan.V.baseChange Joint.hCat_le_Gies).gal t)).val
      1 (cycQ 2 t.val).val ((cycQ 2 t.val).val ^ 2) := by
  refine baseChange_tri_2adic Joint.hCat_le_Gies Catalan.V (fun tCat => ?_) t
  change IsBlockLowerTri
    (Matrix.GeneralLinearGroup.map (ZHat.proj two) ((Catalan.F.vertex 2).gal tCat)).val
    1 (cycQ 2 tCat.val).val ((cycQ 2 tCat.val).val ^ 2)
  rw [Curves.PathFrame.vertex_gal]
  exact poleLine_gal2_blockLowerTri Catalan.poles Catalan.bBasis Catalan.bBasis_spec
    Catalan.xPt Catalan.yPt Catalan.gammaPath tCat

private lemma gies_tri_2adic (t : GK Gieseking.K0) :
    IsBlockLowerTri
      (Matrix.GeneralLinearGroup.map (ZHat.proj two) (Gieseking.V.gal t)).val
      1 (cycQ 2 t.val).val ((cycQ 2 t.val).val ^ 2) := by
  change IsBlockLowerTri
    (Matrix.GeneralLinearGroup.map (ZHat.proj two) ((Gieseking.F.vertex 2).gal t)).val
    1 (cycQ 2 t.val).val ((cycQ 2 t.val).val ^ 2)
  rw [Curves.PathFrame.vertex_gal]
  exact poleLine_gal2_blockLowerTri Gieseking.poles Gieseking.bBasis Gieseking.bBasis_spec
    Gieseking.xPt Gieseking.yPt Gieseking.gammaPath t

theorem V_joint_galC_annihilate
    (lam : ℕ) (hlam_unit : IsUnit (lam : ℤ_[2]))
    (g₀ s₀ : GK Gieseking.K0)
    (hg₀ : (cycQ 2 g₀.val).val = (lam : ℤ_[2]))
    (hs₀ : (cycQ 2 s₀.val).val = 1) :
    let s₁ : GK Gieseking.K0 := g₀ * s₀ * g₀⁻¹ * (s₀⁻¹) ^ lam
    let s₂ : GK Gieseking.K0 := g₀ * s₁ * g₀⁻¹ * (s₁⁻¹) ^ (lam ^ 2)
    Joint.V_joint.galC two s₂ = 1 :=
  joint_galC_annihilate_of_tri Joint.hCat_le_Gies Catalan.V Gieseking.V lam hlam_unit
    g₀ s₀ cat_tri_2adic gies_tri_2adic hg₀ hs₀

end OAI.NumberTheory.Transcendence.Grand
