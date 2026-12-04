# 镍 Nickel

**切换语言**: **简体中文** | [English](https://github.com/QGMoe/Nickel/blob/master/README_EN.md)

<img src="https://raw.githubusercontent.com/QGMoe/Nickel/refs/heads/master/icon/Nickel-4-1.png" alt=""/>

镍（Nickel）是针对 Minecraft Java 1.12.2 的 Forge/Cleanroom/Outlands 加载器平台开发的现代化游戏命令库。镍并非是 Brigadier 的翻版或移植，而是在模组天圆地方（OrbTellusCraft）开发过程中，基于实际需求和痛点，从零设计并开发的项目。镍仍然处于早期开发阶段，不保证 API 稳定性和功能的可用性。

镍与 Brigadier 在设计上有诸多不同之处，但在代码样式上均采用流式构建器和嵌套缩进模式。由于风格类似但设计不同，因此请注意镍和 Brigadier 在类似设计上的关键分歧，避免乱套经验导致的奇妙问题。若使用 AI Agent 驱动开发，由于 AI 并不熟悉镍整体的设计，按 Brigadier 方式编写命令容易出现问题，因此建议让 AI 先熟悉镍，再进行开发。

## 功能 Features

### 命令构建

使用镍，开发者不必编写面条式的代码（这在 1.12.2 社区是个十足的痛点），而是可以编写出下列优雅的代码：

```java
@Nonnull
public static ICommand create(){
    return new CommandBuilder("givefluid")
            .require(2)
            .require("command.givefluid").allow(DefaultPermissionLevel.OP).register() // 对接 Forge 权限 API
//          .usage("不需要，可以自动生成")
            .then($fluid("fluid")
                    .translate("nickel.example.givefluid.fluid.name") // 节点名称国际化
                    .then($players("target")
                            .comment("nickel.example.givefluid.target.comment") // 给参数添加注释
                            .translate("nickel.example.givefluid.target.name")
                            .asOptional() // 省略时默认为执行者自己
                            .then($NBT("tag")
                                    .translate("nickel.example.givefluid.tag.name")
                                    .asOptional()
                                    .defaultAs((node, ctx) -> new NBTTagCompound())
                                    .then(execute(ctx -> {
                                        final Fluid fluid = ctx.get("fluid", FluidSelectorNode.class); // 可选传入参数节点类对象，以保证返回类型正确
                                        final ItemStack bucket = FluidUtil.getFilledBucket(
                                                new FluidStack(fluid, Fluid.BUCKET_VOLUME, ctx.get("tag")));
                                        if (bucket.isEmpty()) throw new NickelRuntimeException(translation("nickel.example.givefluid.no_bucket", fluid.getName())); // 富文本构建便捷方法和专门异常类
                                        for (final Entity player : ctx.getEntities("target"))
                                            ItemHandlerHelper.giveItemToPlayer((EntityPlayer) player, bucket.copy());
                                        ctx.notifyCommandListener("nickel.example.givefluid.success", fluid.getLocalizedName(null));
                                    })))))
            .build();
}
```
上面展示了一个命令 /givefluid 的实现，类似原版的 /give，但给的是流体桶。使用 Nickel 实现，只需十几行代码，便拥有了 Tab 补全、类型校验、语法校验、国际化等功能，反正就是省很多事情啦。

### NBT 库

镍实现了一整套 SNBT 语法解析、NBT 路径功能和 NBT 匹配功能库，且向下迁移了许多高版本语法。镍还拓展了 NBT 路径的能力，让 NBT 路径支持方法调用（什么？！）

例如，使用镍提供的 SNBT 语法解析器，可以解析这样的 SNBT：

```snbt
{
    id: 'minecraft:leather_chestplate',
    Count: 1b,
    tag: {
        display: {
            Name: '\u00A7d镍 \N{SNOWFLAKE} Nickel',
            Lore: ["\U0001F338 にこにこに \U0001F338", 'Made with \N{BLACK HEART SUIT} \x26 Nickel',],
            color: 0xF2_5C_9A,
        },
        HideFlags: 0b0011_1111,
        Unbreakable: bool(1),
        ench: [{id: 34s, lvl: 0x7FFFs},],
        AttributeModifiers: [{
            AttributeName: "generic.movementSpeed",
            Name: "nickel",
            Amount: .15,
            Operation: 2,
            UUIDMost: 0x0123_4567_89AB_CDEFl,
            UUIDLeast: -1_000_000_000_000l,
        }],
        nickel: {
            owner: uuid("1f2e3d4c-5b6a-7980-1a2b-3c4d5e6f7a8b"),
            capacity: 2.5e3f,
            mask: 240ub,
            limit: 4_294_967_295u,
        },
    },
}
```

其中，SNBT 操作（SNBT Operation）特性是可拓展的。只需要在恰当的方法上使用 @SNBTFunction 注解，便可以直接添加新的 SNBT 操作！

例如，天圆地方的测试代码使用了如下方式注册了一个操作，让测试用例更为可读（[源码](https://raw.githubusercontent.com/QGMoe/GeoCraft/ac379f0b0614b50d2c69f4050a12bfc0b8b1eb82/common/src/test/java/moe/qingu/geocraft/world/scheduler/%E5%8F%AF%E6%B5%8B%E8%AF%95%E7%9A%84%E8%AE%A1%E5%88%92%E5%88%BB.java)）：

```java
@Nonnull
@SNBTFunction(name = "blockOf")
@SuppressWarnings("unused")
public static NBTTagInt 标签化方块(final @Nonnull NBTTagString block){
    return new NBTTagInt(Block.REGISTRY.getIDForObject(方块原料._全构造器_.进行映射(词块.of(block.getString())).getBlock()));
}
```

这样，测试用例只需要写（[源码](https://raw.githubusercontent.com/QGMoe/GeoCraft/ac379f0b0614b50d2c69f4050a12bfc0b8b1eb82/common/src/test/resources/data/world/schedule/packed/%EF%BC%88%E5%8F%8D%EF%BC%89%E5%BA%8F%E5%88%97%E5%8C%96/%E6%B5%8B%E8%AF%95V1.in.snbt)）：

```
{
  "version": 1,
  "totalWorldTime": 1000L,
  "block_updating_entries": [
    {"id": blockOf("〇"), "pos": [I;1,1,1], "time": 1},
    {"id": blockOf("石"), "pos": [I;3,64,7], "time": 20},
    {"id": blockOf("圆"), "pos": [I;0,255,0], "time": 100},
    {"id": blockOf("基"), "pos": [I;15,0,15], "time": 0},
    {"id": blockOf("石"), "pos": [I;19,100,23], "time": 50},
    {"id": blockOf("〇"), "pos": [I;5,256,5], "time": 10}, #应丢弃
    {"id": blockOf("〇"), "pos": [I;5,-1,5], "time": 10} #应丢弃
  ]
}
```

注意，镍的解析器不支持注释，这里的注释写法是测试用例读取时特殊处理的。

镍还提供了 1.14+ 版本才有的 NBT 路径语法和相关功能，并且自行拓展了 NBT 路径方法。和 SNBT 操作一样，其他模组也可以通过注解添加自己的方法。

### 客户端功能

尽管镍主要是一个库，但使用镍构建的命令可以自动获取一些独特的功能，这包括一个简易的客户端提示和报错系统（需要客户端安装镍）。该系统可能看起来不如其他的客户端补全模组精美，但它提供的信息并不简陋：

![](https://files.seeusercontent.com/2026/12/04/W4nq/pasted-image-1796366918732.webp)

![](https://files.seeusercontent.com/2026/12/04/a9Jc/pasted-image-1796367005239.webp)

除此之外，还有输出精美的格式化 SNBT 功能：

![](https://files.seeusercontent.com/2026/12/04/Egr8/pasted-image-1796367147486.webp)

请注意，镍不是一个命令补全/语法高亮模组，只有使用镍构建的命令才能享有上述客户端功能。

## 注意事项 

- 不要和 Brigadier 搞混；
- 请记住要说出にこにこに～；
- 如果你是为了一个更好的命令补全或语法高亮模组，镍目前并不适合你；
- Forge 用户不要下载成 Cleanroom/Outlands 版本了，反过来同理；
- 镍仍然处于早期开发，如要使用，注意 API 接口变动；
- 镍的部分功能需要在 Cleanroom/Outlands 环境下才生效，例如 \N{} 转义。

## 为本模组编写代码

### 贡献代码到模组本体

如果你不满足于本模组的某些部分，需要改进，欢迎在 Github 上通过 **Pull Request** 的方式为本模组贡献代码。

目前为止，开发本模组需要 **Java 25 JDK** 环境。本模组同时使用 RetroFuturaGradle 和 Cleanroom 团队定制的 Unimined 工具链进行开发。目前构建流程是 copy [天圆地方](https://github.com/QGMoe/GeoCraft)那边的，详细过程去那边看。