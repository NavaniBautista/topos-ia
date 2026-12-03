# Capítulos 4 y 5. Memorias y una 3-categoría (BB, pp. 94–120)

[← Capítulo 3](cap3.md) · [Índice](README.md) · [Apéndices →](apendices.md)

## Capítulo 4. Desdoblamientos y memorias: LSTM y GRU (pp. 94–112)

Las redes recurrentes con memoria, las LSTM (Hochreiter y Schmidhuber, 1997) y las GRU (Cho y otros, 2014), fueron
durante años el estándar para la voz y la traducción. Cada celda decide, en cada paso de tiempo, cuánto recordar y
cuánto olvidar. El capítulo 4 las mira con la teoría de las catástrofes de René Thom: en cada neurona de una celda
puede aparecer la **cúspide**, la familia de polinomios `z³ + uz + v`, y con ella la biestabilidad, la histéresis y la
ambigüedad.

### §4.1–4.3: las celdas como sitios (pp. 94–102)

BB escriben las celdas LSTM, GRU y MGU como sitios, observan que su dinámica tiene grado 3 y proponen una hipótesis de
estructura universal. Es descriptivo, sin enunciados que demostrar.

### La cúspide (pp. 103–106)

**Qué dicen BB.** En la celda (4.21), cada neurona pasa por el desdoblamiento universal de `z³` (4.25),
`P_{u,v}(z) = z³ + uz + v`, donde `u` y `v` dependen de la entrada nueva. De ahí leen la dinámica de una neurona (p.
105):

* «para `u > 0` parece una función lineal, es monótona»;
* «para `u < 0` hay un único mínimo estable y un único punto silla»;
* «para `u = 0` los puntos críticos chocan»: es el punto de catástrofe;
* según `u` y `v` hay una raíz o tres; tres si y sólo si `4u³ + 27v² < 0`, y en la curva discriminante dos raíces
  chocan y desaparecen juntas;
* si `α` es invertible, el conjunto de inversiones de una capa de `m` neuronas tiene «menos de `3^m`» soluciones.

**En Lean** (`BB/Cusp.lean`). Todo, con la cuenta completa:

```lean
theorem ncard_roots (u v : ℝ) :
    (roots u v).ncard = if Δ u v < 0 then 3 else if 0 < Δ u v ∨ u = 0 then 1 else 2
```

Tres raíces dentro de la cúspide, dos en la curva discriminante fuera del origen, una afuera o en el punto de
catástrofe. Además:

* es monótona exactamente cuando `u ≥ 0`, no sólo para `u > 0` (`strictMono_iff`);
* tiene 2, 1 o 0 puntos críticos según `u < 0`, `u = 0` o `u > 0` (`ncard_crit`);
* para `u < 0`, un mínimo local en `√(−u/3)` y un máximo local en `−√(−u/3)` (`bistable`);
* las inversiones son a lo más `3^m` (`inversions`), y la cota **se alcanza** (`inversions_sharp`), así que «menos de»
  quiere decir «a lo más».

**Demostrado.**

### El Thm 4.1: estabilidad de cada neurona (pp. 103–105)

**Qué dicen BB.** «El mapa `X^w` no es estructuralmente estable en `H` ni en `H × X`, pero cada coordenada, vista como
función […], es estable». La estabilidad vive en las neuronas y no en las capas. BB lo justifican con la teoría del
desdoblamiento universal (Whitney, Thom, Malgrange, Mather), y con una hipótesis suya: en cada neurona puede aparecer
la degeneración cúbica `z³` (p. 104). El corolario: «cada celda cumple un papel» (p. 105).

**En Lean** (`BB/Stability.lean`), su contenido en una variable:

* (4.27) para deformaciones cúbicas: toda deformación `z³ + az² + bz + c` de `z³` es un miembro de la familia de la
  cúspide después de trasladar `z` (Tschirnhaus):

  ```lean
  theorem thm_4_1_unfolding (a b c z : ℝ) :
      z ^ 3 + a * z ^ 2 + b * z + c = P (b - a ^ 2 / 3) (c - a * b / 3 + 2 * a ^ 3 / 27) (z + a / 3)
  ```

* «si `u` no cambia de signo, la dinámica de la neurona es estable»: para `u ≠ 0`, el número de puntos críticos es
  localmente constante (`thm_4_1_stable`);
* en el punto de catástrofe `u = 0`, toda vecindad tiene parámetros con 0 y con 2 puntos críticos
  (`thm_4_1_unstable`);
* el análisis de Whitney de la superficie `(z, u) ↦ (z³ + uz, u)`: su conjunto singular es `u = −3z²`, y todos sus
  puntos son pliegues salvo el origen, que es una cúspide (`whitney_cusp`).

**Caso particular.** No están formalizados: (4.27) para una `F` suave cualquiera, que necesita el teorema de
preparación de Malgrange; la estabilidad estructural de (4.28), que necesita la topología `C^∞` de Whitney; la
inestabilidad de la capa entera, que es el criterio infinitesimal de Mather; ni el paso «por difeomorfismo» del modelo
no lineal (4.21) al polinomial. Mathlib no tiene gérmenes suaves con el teorema de preparación ni esa topología;
formalizarlos sería un proyecto aparte. El corolario no es un enunciado preciso.

### El grupo de trenzas (pp. 106–107)

**Qué dicen BB.** Los lazos alrededor de la curva discriminante, en el plano complejo de los parámetros, forman el
grupo de trenzas de Artin `B₃`, generado por `σ₁` y `σ₂` con la relación `σ₁σ₂σ₁ = σ₂σ₁σ₂`. Su centro está generado
por `c = (σ₁σ₂)³`. Y luego (p. 106): «el cociente por este centro es isomorfo al grupo `B₃/C` generado por
`a = σ₁σ₂σ₁` y `b = σ₁σ₂` con `a² = b³`; el cociente de `B₃/C` por `a²` es el grupo de Möbius `PSL₂(ℤ)` […] y el
cociente de `B₃/C` por `a⁴` es el grupo modular `SL₂(ℤ)`».

**En Lean** (`BB/Braid.lean`, `BB/Center.lean`):

* la relación (`braid`), y que `c` es central y no trivial (`c_central`, `c_ne_one`);
* que `c` genera **todo** el centro, con el lema del ping-pong sobre el semiplano superior:

  ```lean
  theorem center_eq : Subgroup.center B3 = Subgroup.zpowers c
  ```

* los cocientes `𝔖₃` y `SL₂(ℤ)` (`toPerm_surjective`, `toSL_surjective`).

**Una errata.** El cociente de `B₃` por su centro **no** es el grupo `⟨a, b | a² = b³⟩`: ese grupo se proyecta sobre
`ℤ` y el cociente no.

```lean
theorem erratum : IsEmpty (B3 ⧸ Subgroup.zpowers c ≃* G23)
```

**Corregido.** `⟨a, b | a² = b³⟩` es el propio `B₃` (`b3Equiv`, con `c = a²`: `b3Equiv_c`), así que los cocientes de
BB se toman en `B₃`: `B₃/⟨c⟩ ≅ ℤ/2 * ℤ/3`, que es `PSL₂(ℤ)` (`quotientC`), y `B₃/⟨a⁴⟩ ≅ SL₂(ℤ)` (`ker_toSL`,
`quotientCSq`).

La identificación topológica de ese grupo fundamental con `B₃` (Arnold, Gusein-Zade y Varchenko) no está formalizada:
Mathlib no tiene grupos fundamentales de complementos de curvas complejas.

### §4.5: la presemántica de Culioli (pp. 109–111)

El lingüista Antoine Culioli describe una noción («perro», «bueno», «ausente») con un interior donde sus propiedades
son seguras, un exterior donde son falsas y una frontera incierta. BB proponen leer esa frontera con la cúspide. No hay
enunciados.

## Capítulo 5. Una 3-categoría natural de redes profundas (pp. 112–120)

Módulos de atención y de relación, la 2-categoría de una red, los derivadores de Grothendieck y la homotopía de las
pilas: el capítulo 5 es un programa de investigación. No tiene enunciados precisos y nada está formalizado.

## Resumen

| BB | Qué dice | En Lean | Estado |
|---|---|---|---|
| p. 105 | raíces de la cúspide | `ncard_roots` | demostrado |
| p. 105 | monótona para `u > 0` | `strictMono_iff` | demostrado: exactamente `u ≥ 0` |
| p. 105 | mínimo y silla para `u < 0`; choque en `u = 0` | `bistable`, `ncard_crit` | demostrado |
| p. 105 | menos de `3^m` inversiones | `inversions`, `inversions_sharp` | demostrado: a lo más, y se alcanza |
| Thm 4.1, pp. 103–105 | cada neurona es estable, la capa no | `thm_4_1_unfolding`, `thm_4_1_stable`, `thm_4_1_unstable`, `whitney_cusp` | caso particular: una variable |
| p. 106 | `B₃`, su centro | `braid`, `c_central`, `center_eq` | demostrado |
| p. 106 | `B₃/C ≅ ⟨a, b ∣ a² = b³⟩` | `erratum`, `b3Equiv` | errata y corrección |
| p. 106 | cocientes `PSL₂(ℤ)`, `SL₂(ℤ)`, `𝔖₃` | `quotientC`, `quotientCSq`, `toPerm_surjective` | demostrado, en `B₃` |
| §4.5, cap. 5 | Culioli; una 3-categoría | — | programas, sin enunciados |

[← Capítulo 3](cap3.md) · [Índice](README.md) · [Apéndices →](apendices.md)
