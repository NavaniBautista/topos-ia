# Topos-IA: análisis, correcciones y estado (v2)

Jorge Navani Bautista Serrano, investigador independiente. 2 de diciembre de 2026.

Terminología: *gavilla* = sheaf, *pregavilla* = presheaf (uso mexicano). Cada afirmación de este documento remite a
un teorema de Lean demostrado sin `sorry`; lo que no está demostrado se dice explícitamente (§5).

## 1. Historia corta

1. **Repositorio anterior** (`~/research/topos-ia`). Tenía formalizaciones correctas pero sueltas. Ningún teorema
   hablaba de una red funcionando sobre datos, y el resumen del artículo afirmaba una unificación que no existía.
2. **v1 de este repositorio.** Construyó la pregavilla de funcionamiento y leyó lógica e información sobre ella.
   Una revisión hostil encontró cinco cosas:
   * el topos no trabajaba: sólo se usaba el orden;
   * la lógica era externa;
   * con activaciones exactas todo era vacío;
   * la simetría era degenerada;
   * la "pérdida" no era diferenciable.
3. **v2 (este documento).** Responde a cada una con un teorema (plan en `PLAN.md`).

## 2. Errores en la fuente (Belfiore–Bennequin, §1), demostrados

La red de prueba es el bloque residual `res`: `0 → 1 → 2 → 3` con el atajo `1 → 3`. La capa 3 es convergente, con
puntas 1 y 2.

| Afirmación de BB | Qué pasa | Teorema |
|---|---|---|
| `C` es la categoría (libre) de `Γ̄` y es un orden parcial | la categoría libre no es delgada | `not_thin` |
| §1.3: en `A★` y `A` "ponemos el producto" de las actividades entrantes | en el orden parcial no es funtorial: obliga a `proj₂ = f ∘ proj₁` en todo el producto; con `Bool` es falso | `product_not_functorial`, `product_not_functorial_bool` |
| Thm 1.2: puntas y tangs unidas por una flecha irreducible | falso | `not_irreducible` |
| Thm 1.2: `X` son árboles unidos en los puntos minimales | falso | `not_joined_minimal` |

La corrección del §1.3 es la base de todo lo demás. En la tang se ponen las familias **compatibles** (un límite), es
decir, pasos hacia adelante locales.

## 3. El marco: un solo objeto y lo que se demuestra de él

Orden de `X`: `x ≤ y` si y sólo si hay un camino de `y` a `x` en `Γ̄`. Las entradas son maximales y las salidas
minimales.

| # | Resultado | Teorema(s) | Dónde trabaja el topos |
|---|---|---|---|
| 1 | Topos: `Sh(C,J) ≃ Sh(X)`; `J` es la topología generada por las bifurcaciones | `cor_2`, `NetGeneration.J_eq_gen` | — |
| 2 | Funcionamiento: secciones globales de `X^w` = pasos hacia adelante; el de cada muestra es la única sección con sus entradas | `sectionsEquiv`, `section_input_unique` | pregavilla sobre el sitio |
| 3 | Datos: las observables forman un cono sobre `X^w`; los estados se hacen más gruesos hacia la salida | `obs_res`, `states_mono` | — |
| 4 | **Pegado en las fusiones**: los estados de la tang son el ínfimo de los de sus puntas; entropía `H(A) = H(t₁) + H(t₂ ∣ t₁)`; la información de la tang es la conjunta de las ramas | `obs_tang_eq_of_tips`, `states_tang`, `entropy_tang_two`, `mutualInfo_tang` | la cubierta de `J` en `A★` |
| 5 | **Lógica interna**: `D_P ↪ X^w` y `M_P = D_P ⊓ D_¬P` (estados mezclados) son subobjetos; los valores de verdad globales son los conjuntos inferiores de `X`; el valor de verdad de `∃ s ∈ M_P` es el conjunto de capas que no deciden `P`; el topos fuerza `¬∃ s ∈ M_P` en `y` si y sólo si toda capa minimal bajo `y` (salidas y puntas) decide `P` | `imageOf`, `mixedStates`, `truthEquiv`, `exists_mixed_eq_undecided`, `forces_not_mixed_iff` | subobjetos y negación intuicionista |
| 6 | Lógica e información a lo largo de la red: lo decidido, `H(states)` y la información mutua con cualquier etiqueta crecen hacia las entradas; la verdad graduada del Lema 3.2 también | `decided_mono`, `entropy_monotone`, `mutualInfo_monotone`, `truth_monotone` | — (sólo el orden) |
| 7 | Simetría: en una red equivariante `run (h•ω) = h • run ω`, los estados son invariantes y lo decidido es estable bajo el grupo | `run_smul`, `states_smul`, `decided_smul`, `decided_invariant` | — |
| 8 | Aprendizaje: decidir `P` ⟺ verdad booleana de una fórmula QLL; error `k·log 2/p`; átomos suaves que coinciden con los duros en asignaciones duras; pérdida `C^n` en los parámetros | `decided_iff_semB`, `decided_loss_approx`, `softAtoms_hard`, `loss_contDiff` | — |

`Γ.topos_ia` (`ToposIA/Main.lean`) enuncia los puntos 1–8 juntos para toda red, todos los pesos y todo conjunto
finito de datos.

### No vacuidad (`ToposIA/Examples.lean`)

Red `xn`: entrada de datos `d` (capa 0), entrada de **ruido** `n` (capa 1), `2 = d xor n` (convergente) y `3 = d`.

* `nonvacuous`: `P = "d"` se decide en la capa de datos, **se pierde** en `d xor n` y **se recupera** en la tang de
  2, por pegado.
* `undecided_nontrivial`: el valor de verdad "no decidido" no es ni todo ni nada.
* `synergy`: `Q = "d xor n"` no lo decide ninguna de las dos ramas, pero sí la tang que las pega.

El ruido entra como una entrada más. Ése es el modelo estándar de una red estocástica, y es lo que hace que la
lógica y la información no sean triviales.

## 4. Autores: sólo los que aportan un teorema

| Autor | Uso |
|---|---|
| Belfiore–Bennequin | sitio, topos, Thm 1.2, Lema 3.2 (corregidos en §2) |
| Baudot–Bennequin, Vigneaux | entropía como cociclo, regla de la cadena, coborde local |
| Flinkow et al. | lógica cuantitativa (QLL): semánticas y tasa `log 2/p` |
| Caramello–Lafforgue | topología generada (Thm III.1.5) |

Se quitaron `VJP` y `LSEEntropy`: no se conectaban con la red sobre datos.

## 5. Lo que **no** está demostrado

1. **Para estados exactos sin ruido, la monotonía puede ser vacía.** Con capas inyectivas y sin ruido ni
   cuantización, todas las capas separan todas las muestras. Es un hecho, no un defecto: una red determinista
   inyectiva no pierde información. La teoría tiene contenido cuando hay ruido (como entrada) o activaciones
   discretas.
2. **Agrupamientos arbitrarios.** `decided_of_coarsening` cubre agrupamientos que son función de lo que ve la capa.
   La monotonía a lo largo de la red para agrupamientos independientes en cada capa no vale en general.
3. **Clase de información.** `network_entropy_class_ne_zero` es la mitad fácil de Vigneaux (equivale a `H ≠ 0`).
   Que `H¹` esté generado por `H` no está demostrado.
4. **Pegado en el sitio completo.** El pegado se demuestra en los datos (estados de la tang = ínfimo de las puntas).
   La identificación explícita del valor de la gavilla extendida en `A★` con el límite sobre las puntas no se
   construye; se usa la equivalencia abstracta `cor_1`.
5. **Pérdida y pesos.** `loss_contDiff` pide que la asignación suave dependa de forma suave de los parámetros. No se
   construye esa asignación a partir de los pesos `w` de una red concreta.
6. **Fuera de alcance:** el caso continuo (`Ω` infinito) y la convergencia del entrenamiento.

## 6. Verificación

`./build.sh`:

1. compila sin advertencias;
2. prohíbe `sorry`, `admit`, `native_decide` y `axiom`;
3. imprime `#print axioms` de cada resultado citado aquí y exige sólo `propext`, `Classical.choice` y `Quot.sound`;
4. vuelve a verificar cada módulo con `leanchecker`.

Lean 4.33.1, Mathlib `0df444a3`.
