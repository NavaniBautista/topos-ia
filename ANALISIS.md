# Análisis: qué estaba mal en Topos-IA y cómo se corrige

Jorge Navani Bautista Serrano, investigador independiente. 2 de diciembre de 2026.

Terminología: *gavilla* = sheaf, *pregavilla* = presheaf (uso mexicano).

## 1. Diagnóstico del repositorio anterior (`~/research/topos-ia`)

La crítica es correcta: **no había unificación**. Lo que había era una colección de formalizaciones correctas, pero
independientes entre sí:

| Módulo anterior | Qué formalizaba | Problema |
|---|---|---|
| `DnnFork` | el sitio de Belfiore–Bennequin (BB) y su topos | correcto, pero sin la red funcionando encima |
| `Graded` | Lema 3.2 de BB para una función cualquiera `f : X' → X` | no mencionaba la red: `f` era arbitraria |
| `Entropy`, `VigneauxSite` | entropía de Shannon como cociclo; clase no nula | particiones arbitrarias, sin red |
| `QLL`, `LSEEntropy`, `VJP` | lógica cuantitativa, log-sum-exp, retropropagación | sin relación con el sitio ni con la lógica de BB |
| `Invariance`, `DoubleNeg`, `Generation` | simetría, doble negación, topologías generadas | resultados generales de teoría de órdenes y grupos |

Ningún teorema decía algo de **una red concreta funcionando sobre datos** que usara a la vez el sitio, la lógica y
la información. El resumen del artículo afirmaba una unificación que el código no tenía.

Además había un error de fondo en la lectura de BB:

* **El funcionamiento nunca fue una pregavilla sobre el sitio.** En BB §1.3 el valor de `X^w` en una *tang* `A`
  se describe como el **producto** de las actividades de las puntas (tips) que llegan a `A`. Con el producto, las
  restricciones no son compatibles: dos puntas de una misma bifurcación pueden estar conectadas por un camino
  (red residual `0 → 1 → 2`, `0, 2 → 3`), y entonces una familia arbitraria del producto no proviene de ningún
  paso hacia adelante. Lo correcto es el **límite**: familias de las puntas que son compatibles, es decir,
  pasos hacia adelante locales en `↓y`.

Las erratas de BB que ya estaban demostradas se conservan (`ToposIA/Errata.lean`):

* `not_thin`: la categoría libre sobre `Γ̄` no es delgada, así que el sitio debe leerse como un orden parcial;
* `not_irreducible`, `not_joined_minimal`: dos cláusulas del Teorema 1.2 son falsas tal como están enunciadas.

## 2. El diseño nuevo: un solo objeto

Todo se construye a partir de **una red con pesos funcionando sobre un conjunto de datos**:

```
Γ (grafo acíclico de capas)  →  sitio (C, J), poset X, topos Sh(X)          [Site]
pesos w, funciones de capa f  →  pregavilla de funcionamiento X^w sobre X     [Functioning]
                                 secciones globales = pasos hacia adelante
datos Ω, entradas ε           →  run ω = la única sección global con esas entradas
                                 obs y = su restricción al punto y: un cono sobre X^w   [Data]
                                 states y = partición de Ω que y no distingue
```

El orden de `X` es `x ≤ y` si y sólo si hay un camino de `y` a `x` en `Γ̄`; las **entradas son maximales** y las
**salidas minimales**. "Subir por el sitio" significa ir hacia las entradas.

De ese único objeto se leen la lógica, la información, la simetría y el aprendizaje. Cada teorema habla de
`obs`/`states` de la misma red:

| Eje | Teorema principal | Archivo |
|---|---|---|
| Topos | `cor_2`: gavillas en `(C, J)` ≃ gavillas en el espacio de Alexandrov `X`; `J_eq_gen`: `J` es la topología generada por las bifurcaciones | `Site`, `NetGeneration` |
| Funcionamiento | `sectionsEquiv`: secciones globales de `X^w` ≃ familias que cumplen todas las ecuaciones de capa; `section_input_unique`: el paso hacia adelante es la única sección con esas entradas; `activitySheaf`: el funcionamiento como gavilla en el topos | `Functioning` |
| Datos | `obs_res`: las observables forman un cono sobre `X^w`; `states_mono`: las particiones se hacen más gruesas al bajar | `Data` |
| Lógica | `decided_mono`: lo que decide un punto lo decide todo punto por encima; `decided_compl/union/inter`: en cada punto lo decidido es un álgebra de Boole; `undecided`: lo no decidido es un abierto de `X`, es decir, **un valor de verdad del topos**; `truth_monotone`: la verdad graduada del Lema 3.2 crece hacia las entradas; `classical_shadow`: los valores de verdad regulares de `Sh(X)` son los subconjuntos de salidas y puntas | `Logic` |
| Información | `entropy_monotone`: `H(states)` crece hacia las entradas; `mutualInfo_monotone`: la información sobre **cualquier** etiqueta crece hacia las entradas (procesamiento de datos a lo largo de la red); `network_entropy_class_ne_zero`: la entropía es una clase no trivial de la estructura de información de la red | `Information`, `Conditioning` |
| Simetría | `decided_invariant`: una capa invariante sólo decide proposiciones invariantes | `Symmetry` |
| Aprendizaje | `decided_iff_semB`: "y decide P" ⟺ verdad booleana de una fórmula de lógica cuantitativa; `decided_loss_approx`: su valor suave (una pérdida diferenciable) aproxima el criterio con error `k·log 2/p` | `Learning` |

`ToposIA/Main.lean` enuncia **un solo teorema**, `Γ.topos_ia`, válido para toda red, todos los pesos, todo
conjunto finito de datos y toda ley de probabilidad, que contiene los seis ejes. No es una lista de resultados
sueltos: cada conjunción menciona el mismo `obs f w ε`.

## 3. Autores: sólo los que aportan al marco

| Autor | Lo que se usa | Por qué es necesario |
|---|---|---|
| Belfiore–Bennequin | sitio, topos, Teorema 1.2, Lema 3.2 | es el marco mismo (corregido: límite en lugar de producto, erratas) |
| Baudot–Bennequin, Vigneaux | entropía como 1-cociclo, clase no nula | es la información del topos; aquí se aplica a las particiones de la red |
| Flinkow et al. (QLL) | semánticas booleana, aguda y suave; tasa `log 2/p` | convierte la lógica de la red en una pérdida entrenable |
| Blondel–Roulet | log-sum-exp = máximo + entropía | une la conjunción suave de QLL con la entropía de Shannon |
| Caramello–Lafforgue (Thm III.1.5) | la topología generada por una familia estable | identifica `J` como generada por las bifurcaciones |

Lo demás que había en el repositorio anterior (otros autores, el módulo `Dichotomy`, los alias de `Paper.lean`,
los experimentos y el sitio de documentación) **no se trajo**: no aportaba teoremas sobre la red funcionando. Sigue
intacto en `~/research/topos-ia`.

## 4. Límites honestos

1. **Estados exactos.** `states y` identifica muestras con *exactamente* el mismo paso local. Con activaciones
   reales casi todas las muestras son distintas, así que en la práctica los estados se obtienen agrupando
   (k-means, cuantización). `decided_of_coarsening` garantiza que lo que deciden los grupos lo decide la capa, pero
   la monotonía a lo largo de la red **no** está demostrada para agrupamientos arbitrarios: sólo vale si el
   agrupamiento de `x` se calcula a partir del de `y`.
2. **La lógica de los datos es externa.** `Decided` es una propiedad booleana de cada punto. Su conexión con la
   lógica interna (intuicionista) de `Sh(X)` es `undecided`, que es un valor de verdad del topos, y la sombra
   clásica (`classical_shadow`). Falta una semántica de Kripke–Joyal completa para proposiciones sobre los datos.
3. **Datos finitos.** La información usa leyes sobre un `Ω` finito; el caso continuo no está.
4. **Aprendizaje.** Se demuestra la regla de la cadena de la retropropagación (`VJP`, `lemma_1_1`) y que la pérdida
   QLL aproxima el criterio lógico. No hay teoremas de convergencia del entrenamiento.
5. **La clase de información** no nula hereda el resultado de Vigneaux. Requiere que la estructura de la red
   contenga la partición trivial (`netStructure` la añade) y que algún punto tenga entropía positiva.

## 5. Verificación

`./build.sh` hace cuatro comprobaciones:

1. compila la biblioteca completa sin advertencias;
2. prohíbe `sorry`, `admit`, `native_decide` y `axiom`;
3. imprime `#print axioms` de los resultados principales y exige que sólo aparezcan `propext`, `Classical.choice`
   y `Quot.sound`;
4. vuelve a verificar cada módulo con el núcleo (`leanchecker`).

Lean 4.33.1, Mathlib `0df444a3`.
