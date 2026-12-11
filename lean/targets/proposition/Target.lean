import Mathlib

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 0 < d →
    let Coordinate := Fin d × Fin d
    let LocalMatrix := Matrix (Fin d) (Fin d) ℂ
    let MapMatrix := Matrix Coordinate Coordinate ℂ
    let adjoint (A : LocalMatrix) : LocalMatrix := fun i j => star (A j i)
    let matrixUnit (a : Coordinate) : LocalMatrix :=
      fun i j => if (i, j) = a then 1 else 0
    let isGenerator (G : MapMatrix) : Prop :=
      ∃ (H : LocalMatrix) (n : ℕ) (V : Fin n → LocalMatrix),
        adjoint H = H ∧
          ∀ a b : Coordinate,
            let X := matrixUnit b
            let dissipator : LocalMatrix :=
              Finset.univ.sum (fun j : Fin n =>
                let W := V j
                let A := adjoint W * W
                W * X * adjoint W - (1 / 2 : ℂ) • (A * X + X * A))
            G a b = ((Complex.I • (X * H - H * X) + dissipator) : LocalMatrix) a.1 a.2
    let exponential (G : MapMatrix) : MapMatrix :=
      fun a b => tsum (fun k : ℕ => (G ^ k) a b / (Nat.factorial k : ℂ))
    let divisible (T : MapMatrix) : Prop :=
      ∀ ε : ℝ, 0 < ε →
        ∃ generators : List MapMatrix,
          let product : MapMatrix := (generators.map exponential).prod
          (∀ G ∈ generators, isGenerator G) ∧
            ∀ a b : Coordinate, ‖T a b - product a b‖ < ε
    let squaredNorm (x : Coordinate → ℂ) : ℝ :=
      Finset.univ.sum (fun a => Complex.normSq (x a))
    let smallestSingularValue (T : MapMatrix) : ℝ :=
      Real.sqrt (sInf {q : ℝ | ∃ x : Coordinate → ℂ, squaredNorm x = 1 ∧
        q = squaredNorm (fun a => Finset.univ.sum (fun b => T a b * x b))})
    ∀ p : ℝ, 0 < p →
      ((∀ T : MapMatrix, divisible T →
          0 ≤ (Matrix.det T).re ∧
            (Matrix.det T).re ≤ Real.rpow (smallestSingularValue T) p) ↔
        (d = 1 ∨ p ≤ 2 * (d : ℝ) / (1 + Real.sqrt 2)))
