/*
 * Copyright 2026 QGMoe
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2026 QGMoe
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.mc.command.node.parameter;

import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.claim.Claimer;
import moe.qingu.nickel.command.claim.Claimers;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.node.parameter.TokenizeParameterNode;
import moe.qingu.nickel.command.node.parameter.generic.number.IntegerNode;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.mc.command.source.McServerCommandSource;
import moe.qingu.nickel.command.suggestor.DirectSuggestor;
import moe.qingu.nickel.command.suggestor.SerialiseSuggestor;
import moe.qingu.nickel.command.suggestor.Suggestor;
import moe.qingu.nickel.reader.InputReader;
import net.minecraft.world.World;
import net.minecraftforge.common.DimensionManager;
import moe.qingu.nickel.command.context.CommandContext;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;

import static moe.qingu.nickel.text.Texts.translation;

/**
 * @author QiguaiAAAA
 */
public class DimensionNode<S extends McServerCommandSource,B> extends TokenizeParameterNode.Single<World,S,B> {
    public static final DefaultParser<World,McServerCommandSource> DEFAULT_PARSER =
            (node, context) -> context.source.getWorld();
    public static final Suggestor<World,Object,Object> DEFAULT_SUGGESTOR =
            SerialiseSuggestor.<World>ofArray(DimensionManager.getWorlds()).with(DirectSuggestor.of("~"));
    public static final Claimer<Object> DEFAULT_CLAIMER = input -> {
        final int cp = input.read();
        if(cp == '~'){
            if(input.canRead()) return Character.isWhitespace(input.read())? ClaimResult.YES: ClaimResult.NO;
            else return ClaimResult.MAYBE;
        }else if(InputReader.isNumber(cp)){
            input.unread();
            return Claimers.NUMBER.judge(input);
        }else return ClaimResult.NO;
    };

    public DimensionNode(@Nonnull final String name,
                         @Nonnull final OptionalMode optional,
                         @Nullable final ICommandNode<? super S,? super B> child,
                         @Nullable final String localizedName,
                         @Nullable final String comment) {
        super(name, optional, child, localizedName, comment);
        setDefaultParser(DEFAULT_PARSER);
        setSuggestProvider(DEFAULT_SUGGESTOR);
    }

    @Nonnull
    @Override
    public World parse(@Nonnull final String token, @Nonnull final CommandContext<? extends S> context) throws NickelException {
        if("~".equalsIgnoreCase(token)) return context.source.getWorld();
        final int dimension = IntegerNode.getIntegerFromToken(currentBranch, this, token);
        final World world = DimensionManager.getWorld(dimension);
        if(world == null) return context.input.panic(translation("nickel.command.parameter.dimension.not_found",dimension));
        return world;
    }

    @Nonnull
    @Override
    public Class<World> getTypeClass() {
        return World.class;
    }

    @Nonnull
    @Override
    public String getTypeTranslationKey() {
        return "nickel.command.parameter.minecraft.dimension";
    }

    @Nonnull
    @Override
    public String serialise(@Nonnull final World world) {
        return String.valueOf(world.provider.getDimension());
    }

    @Nonnull
    @Override
    public ClaimResult recognise(@Nonnull final InputReader<? extends S> input) {
        return DEFAULT_CLAIMER.judge(input);
    }
}
