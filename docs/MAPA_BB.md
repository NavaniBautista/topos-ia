# Mapa de BB: qué dice cada parte y qué está demostrado

Jorge Navani Bautista Serrano. 3 de diciembre de 2026.

Este mapa sale de una lectura completa de *Topos and Stacks of Deep Neural Networks*, de Jean-Claude Belfiore y
Daniel Bennequin (BB, arXiv:2106.14587v3, 16 de junio de 2022). El artículo tiene cinco capítulos y cinco
apéndices, en 139 páginas más la bibliografía. Para cada parte, el mapa dice en lenguaje llano qué afirma BB y qué
hay de ello en Lean. La lectura completa, en prosa y citando el Lean de principio a fin, está en
[docs/bb](bb/README.md); este mapa es su resumen en tablas.

**Páginas.** Son las impresas en el artículo. En el visor del PDF, cada página es una más.

**Columnas.**

* **Núcleo**: está demostrado en la biblioteca principal (`ToposIA/`). Cada nombre entre comillas invertidas existe;
  lo comprueba `scripts/check_names.py`. La fase F3 de [PLAN_CIERRE.md](../PLAN_CIERRE.md), «BB con datos», agregó
  la parte de §2.3 y §3.1–3.4 que se lee sobre datos.
* **`BB/`**: está demostrado en la biblioteca `BB` de este repositorio, que `BB/Paper.lean` indexa con la numeración
  del artículo. Viene del repositorio de trabajo anterior y pasa las mismas verificaciones que el núcleo. La letra
  dice qué tan fiel es la versión formal:
  * **E**: el enunciado tal cual;
  * **M**: el enunciado en un modelo explícito;
  * **P**: un caso particular;
  * **X**: una errata, es decir, un contraejemplo al enunciado tal como está escrito;
  * **G**: al enunciado le falta una hipótesis;
  * **C**: la versión corregida;
  * **D**: una hipótesis de BB, derivada en lugar de supuesta.

## En una página

**Lo que BB dicen que son sus resultados principales** (p. 5):

| Resultado | Qué dice | Núcleo | `BB/` |
|---|---|---|---|
| Thms 1.1 y 1.2 | caracterizan el topos de una red | el Thm 1.2 en su lectura correcta, con sus dos erratas. El Thm 1.1 no es un enunciado preciso; su contenido demostrable es la fórmula de la derivada del Lema 1.1 (`lemma_1_1`) | E, X; el Thm 1.1 en una lectura (M) |
| Thm 2.1 | una condición geométrica suficiente para que la semántica circule con fluidez en ese topos; BB lo llaman «central» (p. 31) | el caso de los grupos (`invariantSets_eq_of_surjective`) y, sobre datos, qué viaja entre capas (`travels_iff`) y la saturación del Lema 2.4 (`decided_iff_saturated`) | M, con dos hipótesis faltantes (G) |
| Thms 2.2 y 2.3 | las fibraciones, y en particular los objetos fibrantes, de una categoría de modelos cerrada formada por las pilas de las redes con una arquitectura dada; con ellas, una teoría de tipos de Martin-Löf | — | Thm 2.2: E, y dos erratas en su versión relativa (X). Thm 2.3: M, con grupoides |
| §3.4–3.5 | una definición tentativa de la información semántica: cantidades, por homología, y espacios, por homotopía | la entropía de Shannon como cociclo, que es la inspiración de BB (`network_entropy_class_ne_zero`), y el caso booleano, el de Carnap y Bar-Hillel (`CBH.dd_content_nonneg`, `mean_info_eq_entropy`) | en modelos (M o P): las Props 3.4–3.8 y los Lemas 3.4–3.6; además, una errata (X), una hipótesis faltante (G) y una observación crítica |
| Thm 4.1 | las estructuras y la dinámica genéricas de las LSTM | — | P: la cúspide y el teorema de Whitney; los hechos sobre trenzas, con una errata (X) |

**Lo que este proyecto toma de BB.** El capítulo 1 entero, el caso de los grupos de §2.1 y la idea de §2.3, que es
el centro de todo. BB llaman **funcionamiento semántico** a un cociente de las actividades de cada capa, con un mapa
que manda cada clase a una teoría. Proponen además una **información lógica cruda**: la proporción de las
decisiones pedidas que la actividad de una capa predice, promediada sobre las entradas (p. 34). En BB es un esbozo,
sin teoremas. La biblioteca lo hace preciso. Los estados de cada punto son ese cociente en su forma más fina, y «la
actividad predice `P`» quiere decir que `P` es decidida en el estado de la muestra. La fase F3 formalizó la definición
misma de BB y su información cruda (`theory`, `crudeInfo`).

**Lo especulativo.** §3.5, los capítulos 4 (salvo el Thm 4.1) y 5 y buena parte del apéndice E son programas de
investigación: proponen construcciones, pero casi no hacen afirmaciones que se puedan demostrar.

**Cuentas.** BB tienen 48 enunciados numerados (19 lemas, 22 proposiciones y 7 teoremas) y 7 sin número. La
biblioteca `BB` tiene una versión formal de cada uno de los 48, con la fidelidad que indica su letra. El núcleo
tiene 10 de los 48:

* 4 enteros: el Lema 1.1, en un modelo explícito; la Prop 1.1, con la errata de su parte (i); la Prop 1.2; y el
  Thm 1.2, en su lectura correcta;
* 6 en casos particulares: los Lemas 2.1, 2.4 y 3.2, el Thm 2.1 y las Props 3.1 y 3.2, en el caso booleano.

De los 7 sin número tiene 2, los corolarios de las Props 1.1 y 1.2. Tiene además la identidad de las pruebas del
Thm 3.1 y del Lema 3.4, sobre datos (`sat_cond`).

## Capítulo 1. Arquitecturas (pp. 8–19)

| Pasaje | Qué dice | Núcleo | `BB/` |
|---|---|---|---|
| definición, p. 8 | la red es un grafo dirigido sin ciclos | `acyclic` | E |
| §1.2–1.3, pp. 9–12 | las actividades forman una pregavilla `X^w`; cada entrada da una única sección | `Xw`, `section_input_unique`, `section_existsUnique` | E |
| §1.3, pp. 10–12 | la cirugía en cada fusión: la estrella `A★` y la tang `A` | `Fork.Adj`, `Fork.Reach` | E |
| §1.3, p. 11: «sobre `A★` y sobre `A` se pone el producto» | con caminos de distinta longitud, el producto no define un objeto del topos | `product_not_functorial` | X |
| §1.3, p. 12: la gavillificación | «la gavilla asociada a una pregavilla constante C reemplaza C por un producto Cⁿ en `A★`» | — | X |
| Lema 1.1, p. 14 | la derivada respecto de los pesos es una suma sobre caminos de productos de jacobianos | `lemma_1_1`, `backprop`, en un modelo explícito | M |
| Thm 1.1, p. 14 | «la retropropagación es un flujo de transformaciones naturales de W» | — (no es un enunciado preciso) | M, en una lectura |
| Prop 1.1, p. 16 | (i) `C_X` es un poset; (ii)–(iii) las gavillas en C son las pregavillas en `C_X` | (ii)–(iii): `restrict_isEquivalence`, `prop_1_1_iii`. (i) es falsa si C es la categoría libre (`not_thin`) y verdadera si C es el orden | E, X |
| corolario, p. 16 | el topos es el de las pregavillas en `C_X` | `cor_1` | E |
| Prop 1.2 y corolario, p. 17 | y es el de las gavillas en X con la topología de Alexandrov | `prop_1_2`, `cor_2` | E |
| advertencia, p. 18 | el funcionamiento ordinario y la retropropagación no reflejan la complejidad de la lógica Ω | la respuesta, con datos: `exists_mixed_eq_undecided` | — |
| Thm 1.2, p. 18 | «el poset X de una red está hecho de un número finito de árboles, con raíz en los puntos maximales y unidos en los puntos minimales» | tal como está escrito es falso: dos de esos árboles pueden compartir un punto que no es minimal (`not_joined_minimal`) | X |
| la explicación del Thm 1.2, pp. 18–19 | los minimales son salidas o puntas; los maximales, entradas o tangs; «las únicas divergencias posibles ocurren en las puntas» | es la lectura correcta del teorema: `isMin_cases`, `isMax_cases`, `output_isMin`, `input_isMax`, `tang_isMax`, `divergence`; lo recíproco vale sólo en parte (`XorNet.input_tip_not_extremal`) | E |
| p. 19 | «las puntas y las tangs están unidas por una flecha irreducible» | `not_irreducible` | X |
| no está en BB | la topología J es la generada por los forks (fórmula de Caramello y Lafforgue) | `J_eq_gen` | E |

## Capítulo 2. Pilas (pp. 20–44)

### §2.1 Grupoides, invariancia categórica general y lógica (pp. 20–23)

| Pasaje | Qué dice | Núcleo | `BB/` |
|---|---|---|---|
| pp. 20–21 | el topos de un grupo es booleano y sus átomos son las órbitas | `invariantSets`, `isAtom_iff` | M |
| p. 20 | si la red es compatible con la acción, su parte lineal es una convolución | `layer_equivariant_iff`, `finrank_invWeights`, `translation_invariant_iff_conv` | M |
| definición (2.1), p. 22 | la acción de una pila sobre otra, como equivariancia | — | — |
| no está en BB | en una red equivariante, lo decidido es estable bajo el grupo | `decided_smul` | — |

### §2.2 Clasificadores de objetos de las fibras de un topos clasificante (pp. 23–32)

| Pasaje | Qué dice | Núcleo | `BB/` |
|---|---|---|---|
| Prop 2.1, p. 26 | el clasificador del topos de la pila se arma con los clasificadores de las fibras | — | X, y la versión corregida (C) |
| Prop 2.2, pp. 27–28 | si los funtores de transición son morfismos abiertos de sitios, la imagen inversa conmuta con todas las operaciones del cálculo de predicados | — | M |
| Lema 2.1, p. 28 | en el caso booleano, la imagen inversa conmuta con ∀ | el caso de los grupos: `invariantSets_le`, `image_mem`, `forallImage_mem` | M |
| Lema 2.2, p. 28 | para un morfismo de grupos, los subobjetos se corresponden biyectivamente y con toda la lógica | — | E |
| Lema 2.3, p. 29 | si el funtor de transición es una fibración, es un morfismo abierto | — | M, G |
| Lema 2.4, p. 30 | `λ ⊣ τ′`, y `τ′λ` es la saturación | en el modelo de datos: `decided_iff_saturated` | E, M |
| Thm 2.1, p. 31 | si los funtores de transición son fibraciones, las fórmulas y su verdad se propagan en el sentido de la retroalimentación; si además son morfismos de grupoides, sobreyectivos en objetos y en flechas, también en el sentido del funcionamiento; y `λ ∘ τ′ = Id` (2.30) | grupos: `invariantSets_eq_of_surjective`; sobre datos, `travels_iff`, y (2.30) es `image_preimage_realized` | M, G, D |
| definición 2.1, p. 31 | la hipótesis estándar fuerte | — | D, en las pilas de grupoides |

### §2.3 Teorías, interpretación, inferencia y deducción (pp. 32–35)

| Pasaje | Qué dice | Núcleo | `BB/` |
|---|---|---|---|
| pp. 32–33 | lenguajes tipados, teorías e interpretación en un topos (Lambek y Scott) | — (fondo) | — |
| definición, p. 34 | **funcionamiento semántico**: un cociente `D_U` de las actividades de cada capa y un mapa a teorías, coherente con lo que se pide a la salida | sobre datos: el estado de cada muestra (`state`) y la teoría que expresa cada punto (`theory`, `mem_theory_iff`, `theory_congr`) | — |
| observación, p. 34 | en los experimentos, `D_U` sale de neuronas que saturan en pocos valores | es el régimen intermedio del [RELATO](RELATO.md), §6 | — |
| p. 34 | **información lógica cruda**: la proporción de las decisiones pedidas que la actividad predice, promediada sobre las entradas | `crudeInfo`: es la media de las verdades graduadas (`crudeInfo_eq`), crece hacia arriba (`crudeInfo_monotone`) y vale 1 exactamente cuando se decide todo lo pedido (`crudeInfo_eq_one_iff`) | — |
| p. 35 | el aprendizaje semántico: un flujo que aumenta la información semántica | la versión nítida: `decidedLoss_neg_iff_of_card` | — |

### §2.4 La categoría de modelos de una red y su teoría de tipos de Martin-Löf (pp. 35–43)

| Pasaje | Qué dice | Núcleo | `BB/` |
|---|---|---|---|
| Prop 2.3, p. 38 | las fibraciones de la estructura izquierda de Lurie son fibraciones en las fibras | — | M |
| Lema 2.5, p. 38 | en el topos de los Shadoks, los objetos fibrantes son las sobreyecciones | — | M |
| Lemas 2.6–2.7, p. 39 | confluencia y divergencia | — | G: falta `F₀ ≠ ∅` |
| Thm 2.2, p. 39 | las fibraciones de la estructura inyectiva sobre el poset de una red | — | E; su versión relativa, X |
| corolario, p. 40 | los objetos fibrantes | — | E |
| Lema 2.8, p. 42 | una fibración trivial canónica de Cat es una fibración geométrica | — | E |
| Thm 2.3, p. 42 | una estructura de Martin-Löf con las fibraciones geométricas | — | M, con grupoides; la versión con Cat no está |
| §2.5, pp. 43–44 | ¿se puede clasificar esa teoría? | — (es una pregunta) | — |

## Capítulo 3. Dinámica y homología (pp. 45–94)

### §3.1–3.2 Variedades del gato y actividad espontánea (pp. 45–48)

| Pasaje | Qué dice | Núcleo | `BB/` |
|---|---|---|---|
| (3.1)–(3.4), pp. 45–46 | la **variedad del gato**: las actividades de la red que corresponden a una decisión de la salida, como un límite, es decir, una cohomología de grado 0 | arriba de la salida, lo que ella decide está decidido (`decided_of_output`) | M |
| (3.5), p. 47 | actividad espontánea: entradas internas en las tangs | — (es una propuesta) | — |

### §3.3 Fibraciones y cofibraciones de lenguajes y teorías (pp. 48–59)

| Pasaje | Qué dice | Núcleo | `BB/` |
|---|---|---|---|
| Lema 3.1, p. 52 | los monoides de proposiciones forman una pregavilla | — | M |
| Lema 3.2, p. 52 | las teorías que excluyen una proposición forman una pregavilla | el paso de negación de su prueba: `decided_iff_neg_step`; graduado: `neg_step_iff`, `defect_eq_zero_iff`, `truth_eq_one_iff` | M; falso en el modelo del Lema 2.4 (G) |
| corolario, p. 52 | lo mismo sobre la subcategoría | — | M |
| Lema 3.3, p. 53 | copregavillas con `π★` | — | M, G |
| def. 3.1 y Props 3.1–3.2, pp. 53–54 | condicionar una teoría por `Q` es `Q ⇒ T`; es una acción y preserva las teorías que excluyen `P` | en el caso booleano: `CBH.cond`, `CBH.cond_inter`, `CBH.cond_subset_compl` | E |
| Thm 3.1, p. 55 | una cogavilla de módulos sobre los monoides de proposiciones | su identidad, sobre datos: `sat_cond` | M |
| (3.16), p. 55 | la naturalidad de la acción | sobre datos vale exactamente para lo decidido (`cond_natural_iff`) | M, G |
| Prop 3.3, p. 56 | compatibilidad de la acción | — | M |
| (3.22), p. 57 | el funcionamiento refinado por `P`: «una foliación de las actividades» | — | — |
| (3.24), p. 57; p. 58 | la transmisión lógica coincide con la neuronal; «en los experimentos con redes pequeñas verificamos esta coherencia, pero sólo aproximadamente, es decir, con alta probabilidad» | exacta sobre datos (`theory_coherent`); la aproximada es la verdad graduada (`truth_monotone`) | — |
| pp. 58–59 | sólo el acuerdo entre la variedad del gato dinámica y la lógica «merece llamarse semántica» | el acuerdo (`agreement_iff`) vale arriba de la salida (`decided_of_output`, `decided_mono`) | — |

### §3.4 Información semántica: construcciones homológicas (pp. 59–73)

| Pasaje | Qué dice | Núcleo | `BB/` |
|---|---|---|---|
| (3.26)–(3.28), pp. 59–60 | el complejo bar de las funciones de teorías | — | M |
| Prop 3.4, p. 60 | el grado 0 cuenta las proposiciones que vienen de la salida | — | P en una fibra; M en global |
| (3.30), p. 60 | la ecuación de cociclo de grado 0 | — | X |
| Props 3.5–3.6, p. 61 | todo cociclo de grado ≥ 1 es un coborde; BB lo llaman una «decepción» (p. 62) | — | P, M, y una observación crítica: es automático en un monoide finito con elemento absorbente |
| (3.43)–(3.48), pp. 62–64 | la ambigüedad de una capa y una información mutua semántica; la analogía cuántica | — | — |
| Lema 3.4, p. 65 | la naturalidad de la acción monoidal | — | M |
| (3.59)–(3.61), pp. 66–67 | la información mutua semántica y la concavidad | la doble diferencia (3.61): `CBH.dd` | — |
| (3.62)–(3.64), pp. 67–68 | el caso booleano: el contenido de Carnap y Bar-Hillel es cóncavo, y el logaritmo de su versión normalizada es su cantidad de información | `CBH.dd_content_nonneg`, `CBH.dd_log_nonneg`; y un puente: en promedio sobre los datos, la información de Carnap y Bar-Hillel de lo que expresa una capa es la entropía de Shannon de sus estados (`mean_info_eq_entropy`) | — |
| p. 67; p. 130 | la doble diferencia del contenido es 0 cuando `T′ ∧ ¬Q ≤ T`; «una manera natural de obtener una función estrictamente cóncava es aplicar el logaritmo» | `CBH.dd_content_eq_zero`. El logaritmo no basta: si `¬Q ≤ T`, por ejemplo con `Q = ⊤`, la doble diferencia es 0 para cualquier función (`CBH.dd_of_compl_subset`), y aun sin esos casos ninguna función es estrictamente cóncava en cuanto hay dos puntos (`CBH.not_strictConcave`). Sí vale la concavidad simple (3.62) | — |
| (3.65)–(3.71), pp. 68–70 | la independencia inductiva de Carnap y Bar-Hillel (3.65); una comparación entre capas mediante un coborde (3.71) | — | — |
| Lema 3.5, p. 72 | la naturalidad de las operaciones sobre `A′`, suponiendo que la counidad `π★π★` es la identidad | — | M |

### §3.5 Construcciones homotópicas (pp. 73–94)

| Pasaje | Qué dice | Núcleo | `BB/` |
|---|---|---|---|
| pp. 73–84 | el complejo homogéneo; una divergencia de Kullback–Leibler semántica, que BB proponen como distancia bajo la hipótesis de concavidad estricta (p. 77), la de la imprecisión de §3.4; espacios de información como colímites homotópicos | — | — |
| Lema 3.6 y Prop 3.7, p. 85 | una ecuación de Shannon no abeliana | — | M |
| Prop 3.8, p. 86 | los espacios de información cumplen esa ecuación automáticamente | — | M |
| la proposición sin número (3.141), p. 86 | con hipótesis adicionales, la información mutua es la intersección de dos espacios | — | M |
| observación, p. 86 | monotonía de los espacios | — | G |
| pp. 88–94 | el ejemplo de Carnap y Bar-Hillel con tres personas: 64 estados, el grupo 𝔖₃ × D₄ y tres *Ansätze* | — (son conjeturas) | — |

## Capítulo 4. Despliegues y memorias: LSTM y GRU (pp. 94–112)

| Pasaje | Qué dice | Núcleo | `BB/` |
|---|---|---|---|
| §4.1–4.3, pp. 94–102 | las celdas LSTM, GRU y MGU como sitios; el grado 3; una hipótesis de estructura universal | — (descriptivo) | — |
| Thm 4.1, pp. 103–105 | la dinámica de una capa no es estructuralmente estable, pero la de cada neurona sí, al menos en regiones acotadas. Se apoya en la teoría del despliegue universal (Whitney, Thom, Malgrange, Mather) y en una hipótesis de BB: en cada neurona puede aparecer la degeneración cúbica `z³` | — | P: las deformaciones cúbicas, la estabilidad donde `u` no cambia de signo, los pliegues y la cúspide de Whitney |
| corolario, p. 105 | «cada celda cumple un papel» | — (no es un enunciado preciso) | — |
| pp. 105–106 | la cúspide: raíces, monotonía, biestabilidad y una cota de `3^m` para las inversiones | — | E; además, la cota se alcanza |
| pp. 106–109 | el grupo de trenzas B₃: relación, centro, cocientes 𝔖₃, SL₂(ℤ) y PSL₂(ℤ) | — | E; una errata en la presentación del cociente (X) y su versión corregida (C) |
| §4.5, pp. 109–111 | la presemántica de Culioli y la cúspide | — (no hay enunciados) | — |

## Capítulo 5. Una 3-categoría natural de redes profundas (pp. 112–120)

Módulos de atención y de relación, la 2-categoría de una red, los derivadores de Grothendieck y la homotopía de las
pilas. Es un programa: no hay enunciados precisos y nada está formalizado.

## Apéndices (pp. 120–139)

| Apéndice | Qué dice | Núcleo | `BB/` |
|---|---|---|---|
| A, pp. 120–125 | los Ω-conjuntos, o identidades difusas, forman una categoría equivalente a la de las gavillas sobre el *locale* Ω (Props A.1 y A.2) | — | E |
| B, pp. 125–126 | el poset de una red es el espectro de un anillo (Prop B.1) | — | E: todo orden finito es un espectro primo; la forma exacta del anillo, por pasos |
| C, pp. 126–128 | grupoides conexos y su grupo (Prop C.1); un topos de gavillas (Prop C.2) | — | C.1: E. C.2: X |
| D, pp. 128–130 | funciones de información no booleanas en cadenas (Lemas D.1 y D.2, Prop D.1) | — | D.1 y D.2: E. D.1 (la proposición): X, porque ψ_δ no es cóncava. BB terminan con una expectativa: «es natural esperar» que una función así exista en el sitio de toda red (p. 130). Sigue abierta |
| E, pp. 130–139 | información semántica lineal: negaciones tensoriales (Props E.1–E.3, Lemas E.1–E.2, corolario) | — | E, M (la Prop E.2, en los conjuntos); una errata en la p. 135, en dos formas (X) |
